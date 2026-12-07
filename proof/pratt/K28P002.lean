import PrattCompact
import pratt.K28P000
import pratt.K28P001

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.PrattData
open Elkies28.PrattCompact

def cert_17393 : Cert := ⟨17393, 3, [(2, 4, cert_2), (1087, 1, cert_1087)]⟩
def cert_17401 : Cert := ⟨17401, 11, [(2, 3, cert_2), (3, 1, cert_3), (5, 2, cert_5), (29, 1, cert_29)]⟩
def cert_17417 : Cert := ⟨17417, 3, [(2, 3, cert_2), (7, 1, cert_7), (311, 1, cert_311)]⟩
def cert_17419 : Cert := ⟨17419, 3, [(2, 1, cert_2), (3, 1, cert_3), (2903, 1, cert_2903)]⟩
def cert_17431 : Cert := ⟨17431, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (83, 1, cert_83)]⟩
def cert_17443 : Cert := ⟨17443, 2, [(2, 1, cert_2), (3, 3, cert_3), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_17449 : Cert := ⟨17449, 14, [(2, 3, cert_2), (3, 1, cert_3), (727, 1, cert_727)]⟩
def cert_17467 : Cert := ⟨17467, 3, [(2, 1, cert_2), (3, 1, cert_3), (41, 1, cert_41), (71, 1, cert_71)]⟩
def cert_17471 : Cert := ⟨17471, 11, [(2, 1, cert_2), (5, 1, cert_5), (1747, 1, cert_1747)]⟩
def cert_17477 : Cert := ⟨17477, 2, [(2, 2, cert_2), (17, 1, cert_17), (257, 1, cert_257)]⟩
def cert_17483 : Cert := ⟨17483, 2, [(2, 1, cert_2), (8741, 1, cert_8741)]⟩
def cert_17489 : Cert := ⟨17489, 3, [(2, 4, cert_2), (1093, 1, cert_1093)]⟩
def cert_17491 : Cert := ⟨17491, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (53, 1, cert_53)]⟩
def cert_17497 : Cert := ⟨17497, 5, [(2, 3, cert_2), (3, 7, cert_3)]⟩
def cert_17509 : Cert := ⟨17509, 2, [(2, 2, cert_2), (3, 1, cert_3), (1459, 1, cert_1459)]⟩
def cert_17519 : Cert := ⟨17519, 13, [(2, 1, cert_2), (19, 1, cert_19), (461, 1, cert_461)]⟩
def cert_17539 : Cert := ⟨17539, 3, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (79, 1, cert_79)]⟩
def cert_17551 : Cert := ⟨17551, 3, [(2, 1, cert_2), (3, 3, cert_3), (5, 2, cert_5), (13, 1, cert_13)]⟩
def cert_17569 : Cert := ⟨17569, 11, [(2, 5, cert_2), (3, 2, cert_3), (61, 1, cert_61)]⟩
def cert_17573 : Cert := ⟨17573, 2, [(2, 2, cert_2), (23, 1, cert_23), (191, 1, cert_191)]⟩
def cert_17579 : Cert := ⟨17579, 2, [(2, 1, cert_2), (11, 1, cert_11), (17, 1, cert_17), (47, 1, cert_47)]⟩
def cert_17581 : Cert := ⟨17581, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (293, 1, cert_293)]⟩
def cert_17597 : Cert := ⟨17597, 2, [(2, 2, cert_2), (53, 1, cert_53), (83, 1, cert_83)]⟩
def cert_17599 : Cert := ⟨17599, 6, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (419, 1, cert_419)]⟩
def cert_17609 : Cert := ⟨17609, 3, [(2, 3, cert_2), (31, 1, cert_31), (71, 1, cert_71)]⟩
def cert_17623 : Cert := ⟨17623, 3, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (89, 1, cert_89)]⟩
def cert_17627 : Cert := ⟨17627, 2, [(2, 1, cert_2), (7, 1, cert_7), (1259, 1, cert_1259)]⟩
def cert_17657 : Cert := ⟨17657, 3, [(2, 3, cert_2), (2207, 1, cert_2207)]⟩
def cert_17659 : Cert := ⟨17659, 3, [(2, 1, cert_2), (3, 4, cert_3), (109, 1, cert_109)]⟩
def cert_17669 : Cert := ⟨17669, 2, [(2, 2, cert_2), (7, 1, cert_7), (631, 1, cert_631)]⟩
def cert_17681 : Cert := ⟨17681, 3, [(2, 4, cert_2), (5, 1, cert_5), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_17683 : Cert := ⟨17683, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (421, 1, cert_421)]⟩
def cert_17707 : Cert := ⟨17707, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (227, 1, cert_227)]⟩
def cert_17713 : Cert := ⟨17713, 7, [(2, 4, cert_2), (3, 3, cert_3), (41, 1, cert_41)]⟩
def cert_17729 : Cert := ⟨17729, 3, [(2, 6, cert_2), (277, 1, cert_277)]⟩
def cert_17737 : Cert := ⟨17737, 7, [(2, 3, cert_2), (3, 1, cert_3), (739, 1, cert_739)]⟩
def cert_17747 : Cert := ⟨17747, 2, [(2, 1, cert_2), (19, 1, cert_19), (467, 1, cert_467)]⟩
def cert_17749 : Cert := ⟨17749, 2, [(2, 2, cert_2), (3, 2, cert_3), (17, 1, cert_17), (29, 1, cert_29)]⟩
def cert_17761 : Cert := ⟨17761, 19, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (37, 1, cert_37)]⟩
def cert_17783 : Cert := ⟨17783, 5, [(2, 1, cert_2), (17, 1, cert_17), (523, 1, cert_523)]⟩
def cert_17789 : Cert := ⟨17789, 2, [(2, 2, cert_2), (4447, 1, cert_4447)]⟩
def cert_17791 : Cert := ⟨17791, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (593, 1, cert_593)]⟩
def cert_17807 : Cert := ⟨17807, 5, [(2, 1, cert_2), (29, 1, cert_29), (307, 1, cert_307)]⟩
def cert_17827 : Cert := ⟨17827, 2, [(2, 1, cert_2), (3, 1, cert_3), (2971, 1, cert_2971)]⟩
def cert_17837 : Cert := ⟨17837, 2, [(2, 2, cert_2), (7, 3, cert_7), (13, 1, cert_13)]⟩
def cert_17839 : Cert := ⟨17839, 6, [(2, 1, cert_2), (3, 2, cert_3), (991, 1, cert_991)]⟩
def cert_17851 : Cert := ⟨17851, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (7, 1, cert_7), (17, 1, cert_17)]⟩
def cert_17863 : Cert := ⟨17863, 6, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (229, 1, cert_229)]⟩
def cert_17881 : Cert := ⟨17881, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (149, 1, cert_149)]⟩
def cert_17891 : Cert := ⟨17891, 2, [(2, 1, cert_2), (5, 1, cert_5), (1789, 1, cert_1789)]⟩
def cert_17903 : Cert := ⟨17903, 5, [(2, 1, cert_2), (8951, 1, cert_8951)]⟩
def cert_17909 : Cert := ⟨17909, 2, [(2, 2, cert_2), (11, 2, cert_11), (37, 1, cert_37)]⟩
def cert_17911 : Cert := ⟨17911, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (199, 1, cert_199)]⟩
def cert_17921 : Cert := ⟨17921, 3, [(2, 9, cert_2), (5, 1, cert_5), (7, 1, cert_7)]⟩
def cert_17923 : Cert := ⟨17923, 2, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (103, 1, cert_103)]⟩
def cert_17929 : Cert := ⟨17929, 11, [(2, 3, cert_2), (3, 3, cert_3), (83, 1, cert_83)]⟩
def cert_17939 : Cert := ⟨17939, 2, [(2, 1, cert_2), (8969, 1, cert_8969)]⟩
def cert_17957 : Cert := ⟨17957, 2, [(2, 2, cert_2), (67, 2, cert_67)]⟩
def cert_17959 : Cert := ⟨17959, 6, [(2, 1, cert_2), (3, 1, cert_3), (41, 1, cert_41), (73, 1, cert_73)]⟩
def cert_17971 : Cert := ⟨17971, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (599, 1, cert_599)]⟩
def cert_17977 : Cert := ⟨17977, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (107, 1, cert_107)]⟩
def cert_17981 : Cert := ⟨17981, 2, [(2, 2, cert_2), (5, 1, cert_5), (29, 1, cert_29), (31, 1, cert_31)]⟩
def cert_17987 : Cert := ⟨17987, 5, [(2, 1, cert_2), (17, 1, cert_17), (23, 2, cert_23)]⟩
def cert_17989 : Cert := ⟨17989, 2, [(2, 2, cert_2), (3, 1, cert_3), (1499, 1, cert_1499)]⟩
def cert_18013 : Cert := ⟨18013, 2, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (79, 1, cert_79)]⟩
def cert_18041 : Cert := ⟨18041, 3, [(2, 3, cert_2), (5, 1, cert_5), (11, 1, cert_11), (41, 1, cert_41)]⟩
def cert_18043 : Cert := ⟨18043, 2, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (97, 1, cert_97)]⟩
def cert_18047 : Cert := ⟨18047, 5, [(2, 1, cert_2), (7, 1, cert_7), (1289, 1, cert_1289)]⟩
def cert_18049 : Cert := ⟨18049, 13, [(2, 7, cert_2), (3, 1, cert_3), (47, 1, cert_47)]⟩
def cert_18059 : Cert := ⟨18059, 2, [(2, 1, cert_2), (9029, 1, cert_9029)]⟩
def cert_18061 : Cert := ⟨18061, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (43, 1, cert_43)]⟩
def cert_18077 : Cert := ⟨18077, 2, [(2, 2, cert_2), (4519, 1, cert_4519)]⟩
def cert_18089 : Cert := ⟨18089, 3, [(2, 3, cert_2), (7, 1, cert_7), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_18097 : Cert := ⟨18097, 5, [(2, 4, cert_2), (3, 1, cert_3), (13, 1, cert_13), (29, 1, cert_29)]⟩
def cert_18119 : Cert := ⟨18119, 17, [(2, 1, cert_2), (9059, 1, cert_9059)]⟩
def cert_18121 : Cert := ⟨18121, 23, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (151, 1, cert_151)]⟩
def cert_18127 : Cert := ⟨18127, 3, [(2, 1, cert_2), (3, 2, cert_3), (19, 1, cert_19), (53, 1, cert_53)]⟩
def cert_18131 : Cert := ⟨18131, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 2, cert_7), (37, 1, cert_37)]⟩
def cert_18133 : Cert := ⟨18133, 5, [(2, 2, cert_2), (3, 1, cert_3), (1511, 1, cert_1511)]⟩
def cert_18143 : Cert := ⟨18143, 5, [(2, 1, cert_2), (47, 1, cert_47), (193, 1, cert_193)]⟩
def cert_18149 : Cert := ⟨18149, 2, [(2, 2, cert_2), (13, 1, cert_13), (349, 1, cert_349)]⟩
def cert_18169 : Cert := ⟨18169, 11, [(2, 3, cert_2), (3, 1, cert_3), (757, 1, cert_757)]⟩
def cert_18181 : Cert := ⟨18181, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (101, 1, cert_101)]⟩
def cert_18191 : Cert := ⟨18191, 29, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (107, 1, cert_107)]⟩
def cert_18199 : Cert := ⟨18199, 11, [(2, 1, cert_2), (3, 3, cert_3), (337, 1, cert_337)]⟩
def cert_18211 : Cert := ⟨18211, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (607, 1, cert_607)]⟩
def cert_18217 : Cert := ⟨18217, 7, [(2, 3, cert_2), (3, 2, cert_3), (11, 1, cert_11), (23, 1, cert_23)]⟩
def cert_18223 : Cert := ⟨18223, 3, [(2, 1, cert_2), (3, 1, cert_3), (3037, 1, cert_3037)]⟩
def cert_18229 : Cert := ⟨18229, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 2, cert_7), (31, 1, cert_31)]⟩
def cert_18233 : Cert := ⟨18233, 3, [(2, 3, cert_2), (43, 1, cert_43), (53, 1, cert_53)]⟩
def cert_18251 : Cert := ⟨18251, 2, [(2, 1, cert_2), (5, 3, cert_5), (73, 1, cert_73)]⟩
def cert_18253 : Cert := ⟨18253, 5, [(2, 2, cert_2), (3, 3, cert_3), (13, 2, cert_13)]⟩
def cert_18257 : Cert := ⟨18257, 5, [(2, 4, cert_2), (7, 1, cert_7), (163, 1, cert_163)]⟩
def cert_18269 : Cert := ⟨18269, 2, [(2, 2, cert_2), (4567, 1, cert_4567)]⟩
def cert_18287 : Cert := ⟨18287, 5, [(2, 1, cert_2), (41, 1, cert_41), (223, 1, cert_223)]⟩
def cert_18289 : Cert := ⟨18289, 13, [(2, 4, cert_2), (3, 2, cert_3), (127, 1, cert_127)]⟩
def cert_18301 : Cert := ⟨18301, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (61, 1, cert_61)]⟩
def cert_18307 : Cert := ⟨18307, 11, [(2, 1, cert_2), (3, 4, cert_3), (113, 1, cert_113)]⟩
def cert_18311 : Cert := ⟨18311, 13, [(2, 1, cert_2), (5, 1, cert_5), (1831, 1, cert_1831)]⟩
def cert_18313 : Cert := ⟨18313, 10, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (109, 1, cert_109)]⟩
def cert_18329 : Cert := ⟨18329, 3, [(2, 3, cert_2), (29, 1, cert_29), (79, 1, cert_79)]⟩
def cert_18341 : Cert := ⟨18341, 3, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (131, 1, cert_131)]⟩
def cert_18353 : Cert := ⟨18353, 3, [(2, 4, cert_2), (31, 1, cert_31), (37, 1, cert_37)]⟩
def cert_18367 : Cert := ⟨18367, 3, [(2, 1, cert_2), (3, 1, cert_3), (3061, 1, cert_3061)]⟩
def cert_18371 : Cert := ⟨18371, 11, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (167, 1, cert_167)]⟩
def cert_18379 : Cert := ⟨18379, 3, [(2, 1, cert_2), (3, 2, cert_3), (1021, 1, cert_1021)]⟩
def cert_18397 : Cert := ⟨18397, 6, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (73, 1, cert_73)]⟩
def cert_18401 : Cert := ⟨18401, 3, [(2, 5, cert_2), (5, 2, cert_5), (23, 1, cert_23)]⟩
def cert_18413 : Cert := ⟨18413, 2, [(2, 2, cert_2), (4603, 1, cert_4603)]⟩
def cert_18427 : Cert := ⟨18427, 2, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (83, 1, cert_83)]⟩
def cert_18433 : Cert := ⟨18433, 5, [(2, 11, cert_2), (3, 2, cert_3)]⟩
def cert_18439 : Cert := ⟨18439, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (439, 1, cert_439)]⟩
def cert_18443 : Cert := ⟨18443, 2, [(2, 1, cert_2), (9221, 1, cert_9221)]⟩
def cert_18451 : Cert := ⟨18451, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 2, cert_5), (41, 1, cert_41)]⟩
def cert_18457 : Cert := ⟨18457, 5, [(2, 3, cert_2), (3, 1, cert_3), (769, 1, cert_769)]⟩
def cert_18461 : Cert := ⟨18461, 2, [(2, 2, cert_2), (5, 1, cert_5), (13, 1, cert_13), (71, 1, cert_71)]⟩
def cert_18481 : Cert := ⟨18481, 13, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_18493 : Cert := ⟨18493, 2, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (67, 1, cert_67)]⟩
def cert_18503 : Cert := ⟨18503, 5, [(2, 1, cert_2), (11, 1, cert_11), (29, 2, cert_29)]⟩
def cert_18517 : Cert := ⟨18517, 6, [(2, 2, cert_2), (3, 1, cert_3), (1543, 1, cert_1543)]⟩
def cert_18521 : Cert := ⟨18521, 3, [(2, 3, cert_2), (5, 1, cert_5), (463, 1, cert_463)]⟩
def cert_18523 : Cert := ⟨18523, 3, [(2, 1, cert_2), (3, 3, cert_3), (7, 3, cert_7)]⟩
def cert_18539 : Cert := ⟨18539, 6, [(2, 1, cert_2), (13, 1, cert_13), (23, 1, cert_23), (31, 1, cert_31)]⟩
def cert_18541 : Cert := ⟨18541, 6, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (103, 1, cert_103)]⟩
def cert_18553 : Cert := ⟨18553, 5, [(2, 3, cert_2), (3, 1, cert_3), (773, 1, cert_773)]⟩
def cert_18583 : Cert := ⟨18583, 3, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (163, 1, cert_163)]⟩
def cert_18587 : Cert := ⟨18587, 2, [(2, 1, cert_2), (9293, 1, cert_9293)]⟩
def cert_18593 : Cert := ⟨18593, 3, [(2, 5, cert_2), (7, 1, cert_7), (83, 1, cert_83)]⟩
def cert_18617 : Cert := ⟨18617, 3, [(2, 3, cert_2), (13, 1, cert_13), (179, 1, cert_179)]⟩
def cert_18637 : Cert := ⟨18637, 2, [(2, 2, cert_2), (3, 1, cert_3), (1553, 1, cert_1553)]⟩
def cert_18661 : Cert := ⟨18661, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (311, 1, cert_311)]⟩
def cert_18671 : Cert := ⟨18671, 7, [(2, 1, cert_2), (5, 1, cert_5), (1867, 1, cert_1867)]⟩
def cert_18679 : Cert := ⟨18679, 6, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (283, 1, cert_283)]⟩
def cert_18691 : Cert := ⟨18691, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (89, 1, cert_89)]⟩
def cert_18701 : Cert := ⟨18701, 2, [(2, 2, cert_2), (5, 2, cert_5), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_18713 : Cert := ⟨18713, 3, [(2, 3, cert_2), (2339, 1, cert_2339)]⟩
def cert_18719 : Cert := ⟨18719, 7, [(2, 1, cert_2), (7, 2, cert_7), (191, 1, cert_191)]⟩
def cert_18731 : Cert := ⟨18731, 2, [(2, 1, cert_2), (5, 1, cert_5), (1873, 1, cert_1873)]⟩
def cert_18743 : Cert := ⟨18743, 5, [(2, 1, cert_2), (9371, 1, cert_9371)]⟩
def cert_18749 : Cert := ⟨18749, 2, [(2, 2, cert_2), (43, 1, cert_43), (109, 1, cert_109)]⟩
def cert_18757 : Cert := ⟨18757, 2, [(2, 2, cert_2), (3, 2, cert_3), (521, 1, cert_521)]⟩
def cert_18773 : Cert := ⟨18773, 2, [(2, 2, cert_2), (13, 1, cert_13), (19, 2, cert_19)]⟩
def cert_18787 : Cert := ⟨18787, 2, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (101, 1, cert_101)]⟩
def cert_18793 : Cert := ⟨18793, 5, [(2, 3, cert_2), (3, 4, cert_3), (29, 1, cert_29)]⟩
def cert_18797 : Cert := ⟨18797, 3, [(2, 2, cert_2), (37, 1, cert_37), (127, 1, cert_127)]⟩
def cert_18803 : Cert := ⟨18803, 5, [(2, 1, cert_2), (7, 1, cert_7), (17, 1, cert_17), (79, 1, cert_79)]⟩
def cert_18839 : Cert := ⟨18839, 7, [(2, 1, cert_2), (9419, 1, cert_9419)]⟩
def cert_18859 : Cert := ⟨18859, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (449, 1, cert_449)]⟩
def cert_18869 : Cert := ⟨18869, 2, [(2, 2, cert_2), (53, 1, cert_53), (89, 1, cert_89)]⟩
def cert_18899 : Cert := ⟨18899, 2, [(2, 1, cert_2), (11, 1, cert_11), (859, 1, cert_859)]⟩
def cert_18911 : Cert := ⟨18911, 14, [(2, 1, cert_2), (5, 1, cert_5), (31, 1, cert_31), (61, 1, cert_61)]⟩
def cert_18913 : Cert := ⟨18913, 7, [(2, 5, cert_2), (3, 1, cert_3), (197, 1, cert_197)]⟩
def cert_18917 : Cert := ⟨18917, 2, [(2, 2, cert_2), (4729, 1, cert_4729)]⟩
def cert_18919 : Cert := ⟨18919, 3, [(2, 1, cert_2), (3, 2, cert_3), (1051, 1, cert_1051)]⟩
def cert_18947 : Cert := ⟨18947, 2, [(2, 1, cert_2), (9473, 1, cert_9473)]⟩
def cert_18959 : Cert := ⟨18959, 13, [(2, 1, cert_2), (9479, 1, cert_9479)]⟩
def cert_18973 : Cert := ⟨18973, 2, [(2, 2, cert_2), (3, 2, cert_3), (17, 1, cert_17), (31, 1, cert_31)]⟩
def cert_18979 : Cert := ⟨18979, 2, [(2, 1, cert_2), (3, 1, cert_3), (3163, 1, cert_3163)]⟩
def cert_19001 : Cert := ⟨19001, 3, [(2, 3, cert_2), (5, 3, cert_5), (19, 1, cert_19)]⟩
def cert_19009 : Cert := ⟨19009, 23, [(2, 6, cert_2), (3, 3, cert_3), (11, 1, cert_11)]⟩
def cert_19013 : Cert := ⟨19013, 2, [(2, 2, cert_2), (7, 2, cert_7), (97, 1, cert_97)]⟩
def cert_19031 : Cert := ⟨19031, 11, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (173, 1, cert_173)]⟩
def cert_19037 : Cert := ⟨19037, 2, [(2, 2, cert_2), (4759, 1, cert_4759)]⟩
def cert_19051 : Cert := ⟨19051, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (127, 1, cert_127)]⟩
def cert_19069 : Cert := ⟨19069, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (227, 1, cert_227)]⟩
def cert_19073 : Cert := ⟨19073, 3, [(2, 7, cert_2), (149, 1, cert_149)]⟩
def cert_19079 : Cert := ⟨19079, 7, [(2, 1, cert_2), (9539, 1, cert_9539)]⟩
def cert_19081 : Cert := ⟨19081, 17, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (53, 1, cert_53)]⟩
def cert_19087 : Cert := ⟨19087, 19, [(2, 1, cert_2), (3, 1, cert_3), (3181, 1, cert_3181)]⟩
def cert_19121 : Cert := ⟨19121, 6, [(2, 4, cert_2), (5, 1, cert_5), (239, 1, cert_239)]⟩
def cert_19139 : Cert := ⟨19139, 2, [(2, 1, cert_2), (7, 1, cert_7), (1367, 1, cert_1367)]⟩
def cert_19141 : Cert := ⟨19141, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (29, 1, cert_29)]⟩
def cert_19157 : Cert := ⟨19157, 2, [(2, 2, cert_2), (4789, 1, cert_4789)]⟩
def cert_19163 : Cert := ⟨19163, 2, [(2, 1, cert_2), (11, 1, cert_11), (13, 1, cert_13), (67, 1, cert_67)]⟩
def cert_19181 : Cert := ⟨19181, 2, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (137, 1, cert_137)]⟩
def cert_19183 : Cert := ⟨19183, 3, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (139, 1, cert_139)]⟩
def cert_19207 : Cert := ⟨19207, 5, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (97, 1, cert_97)]⟩
def cert_19211 : Cert := ⟨19211, 6, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (113, 1, cert_113)]⟩
def cert_19213 : Cert := ⟨19213, 5, [(2, 2, cert_2), (3, 1, cert_3), (1601, 1, cert_1601)]⟩
def cert_19219 : Cert := ⟨19219, 2, [(2, 1, cert_2), (3, 1, cert_3), (3203, 1, cert_3203)]⟩
def cert_19231 : Cert := ⟨19231, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (641, 1, cert_641)]⟩
def cert_19237 : Cert := ⟨19237, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (229, 1, cert_229)]⟩
def cert_19249 : Cert := ⟨19249, 7, [(2, 4, cert_2), (3, 1, cert_3), (401, 1, cert_401)]⟩
def cert_19259 : Cert := ⟨19259, 2, [(2, 1, cert_2), (9629, 1, cert_9629)]⟩
def cert_19267 : Cert := ⟨19267, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 2, cert_13), (19, 1, cert_19)]⟩
def cert_19273 : Cert := ⟨19273, 5, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (73, 1, cert_73)]⟩
def cert_19289 : Cert := ⟨19289, 3, [(2, 3, cert_2), (2411, 1, cert_2411)]⟩
def cert_19301 : Cert := ⟨19301, 2, [(2, 2, cert_2), (5, 2, cert_5), (193, 1, cert_193)]⟩
def cert_19309 : Cert := ⟨19309, 6, [(2, 2, cert_2), (3, 1, cert_3), (1609, 1, cert_1609)]⟩
def cert_19319 : Cert := ⟨19319, 11, [(2, 1, cert_2), (13, 1, cert_13), (743, 1, cert_743)]⟩
def cert_19333 : Cert := ⟨19333, 2, [(2, 2, cert_2), (3, 3, cert_3), (179, 1, cert_179)]⟩
def cert_19373 : Cert := ⟨19373, 2, [(2, 2, cert_2), (29, 1, cert_29), (167, 1, cert_167)]⟩
def cert_19379 : Cert := ⟨19379, 2, [(2, 1, cert_2), (9689, 1, cert_9689)]⟩
def cert_19381 : Cert := ⟨19381, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_19387 : Cert := ⟨19387, 2, [(2, 1, cert_2), (3, 3, cert_3), (359, 1, cert_359)]⟩
def cert_19391 : Cert := ⟨19391, 11, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (277, 1, cert_277)]⟩
def cert_19403 : Cert := ⟨19403, 2, [(2, 1, cert_2), (89, 1, cert_89), (109, 1, cert_109)]⟩
def cert_19417 : Cert := ⟨19417, 5, [(2, 3, cert_2), (3, 1, cert_3), (809, 1, cert_809)]⟩
def cert_19421 : Cert := ⟨19421, 3, [(2, 2, cert_2), (5, 1, cert_5), (971, 1, cert_971)]⟩
def cert_19423 : Cert := ⟨19423, 3, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (83, 1, cert_83)]⟩
def cert_19427 : Cert := ⟨19427, 2, [(2, 1, cert_2), (11, 1, cert_11), (883, 1, cert_883)]⟩
def cert_19429 : Cert := ⟨19429, 6, [(2, 2, cert_2), (3, 1, cert_3), (1619, 1, cert_1619)]⟩
def cert_19433 : Cert := ⟨19433, 3, [(2, 3, cert_2), (7, 1, cert_7), (347, 1, cert_347)]⟩
def cert_19441 : Cert := ⟨19441, 13, [(2, 4, cert_2), (3, 5, cert_3), (5, 1, cert_5)]⟩
def cert_19447 : Cert := ⟨19447, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (463, 1, cert_463)]⟩
def cert_19457 : Cert := ⟨19457, 3, [(2, 10, cert_2), (19, 1, cert_19)]⟩
def cert_19463 : Cert := ⟨19463, 5, [(2, 1, cert_2), (37, 1, cert_37), (263, 1, cert_263)]⟩
def cert_19469 : Cert := ⟨19469, 2, [(2, 2, cert_2), (31, 1, cert_31), (157, 1, cert_157)]⟩
def cert_19471 : Cert := ⟨19471, 11, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (59, 1, cert_59)]⟩
def cert_19477 : Cert := ⟨19477, 6, [(2, 2, cert_2), (3, 2, cert_3), (541, 1, cert_541)]⟩
def cert_19483 : Cert := ⟨19483, 2, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (191, 1, cert_191)]⟩
def cert_19489 : Cert := ⟨19489, 19, [(2, 5, cert_2), (3, 1, cert_3), (7, 1, cert_7), (29, 1, cert_29)]⟩
def cert_19501 : Cert := ⟨19501, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 3, cert_5), (13, 1, cert_13)]⟩
def cert_19507 : Cert := ⟨19507, 2, [(2, 1, cert_2), (3, 1, cert_3), (3251, 1, cert_3251)]⟩
def cert_19531 : Cert := ⟨19531, 13, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (31, 1, cert_31)]⟩
def cert_19541 : Cert := ⟨19541, 2, [(2, 2, cert_2), (5, 1, cert_5), (977, 1, cert_977)]⟩
def cert_19543 : Cert := ⟨19543, 3, [(2, 1, cert_2), (3, 1, cert_3), (3257, 1, cert_3257)]⟩
def cert_19553 : Cert := ⟨19553, 3, [(2, 5, cert_2), (13, 1, cert_13), (47, 1, cert_47)]⟩
def cert_19559 : Cert := ⟨19559, 13, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (127, 1, cert_127)]⟩
def cert_19571 : Cert := ⟨19571, 2, [(2, 1, cert_2), (5, 1, cert_5), (19, 1, cert_19), (103, 1, cert_103)]⟩
def cert_19577 : Cert := ⟨19577, 3, [(2, 3, cert_2), (2447, 1, cert_2447)]⟩
def cert_19583 : Cert := ⟨19583, 5, [(2, 1, cert_2), (9791, 1, cert_9791)]⟩
def cert_19597 : Cert := ⟨19597, 2, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (71, 1, cert_71)]⟩
def cert_19603 : Cert := ⟨19603, 2, [(2, 1, cert_2), (3, 4, cert_3), (11, 2, cert_11)]⟩
def cert_19609 : Cert := ⟨19609, 13, [(2, 3, cert_2), (3, 1, cert_3), (19, 1, cert_19), (43, 1, cert_43)]⟩
def cert_19661 : Cert := ⟨19661, 2, [(2, 2, cert_2), (5, 1, cert_5), (983, 1, cert_983)]⟩
def cert_19681 : Cert := ⟨19681, 11, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (41, 1, cert_41)]⟩
def cert_19687 : Cert := ⟨19687, 5, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (193, 1, cert_193)]⟩
def cert_19699 : Cert := ⟨19699, 7, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (67, 1, cert_67)]⟩
def cert_19709 : Cert := ⟨19709, 2, [(2, 2, cert_2), (13, 1, cert_13), (379, 1, cert_379)]⟩
def cert_19717 : Cert := ⟨19717, 2, [(2, 2, cert_2), (3, 1, cert_3), (31, 1, cert_31), (53, 1, cert_53)]⟩
def cert_19727 : Cert := ⟨19727, 5, [(2, 1, cert_2), (7, 1, cert_7), (1409, 1, cert_1409)]⟩
def cert_19739 : Cert := ⟨19739, 2, [(2, 1, cert_2), (71, 1, cert_71), (139, 1, cert_139)]⟩
def cert_19751 : Cert := ⟨19751, 7, [(2, 1, cert_2), (5, 3, cert_5), (79, 1, cert_79)]⟩
def cert_19753 : Cert := ⟨19753, 5, [(2, 3, cert_2), (3, 1, cert_3), (823, 1, cert_823)]⟩
def cert_19759 : Cert := ⟨19759, 3, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (89, 1, cert_89)]⟩
def cert_19763 : Cert := ⟨19763, 2, [(2, 1, cert_2), (41, 1, cert_41), (241, 1, cert_241)]⟩
def cert_19777 : Cert := ⟨19777, 11, [(2, 6, cert_2), (3, 1, cert_3), (103, 1, cert_103)]⟩
def cert_19793 : Cert := ⟨19793, 3, [(2, 4, cert_2), (1237, 1, cert_1237)]⟩
def cert_19801 : Cert := ⟨19801, 13, [(2, 3, cert_2), (3, 2, cert_3), (5, 2, cert_5), (11, 1, cert_11)]⟩
def cert_19813 : Cert := ⟨19813, 2, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (127, 1, cert_127)]⟩
def cert_19819 : Cert := ⟨19819, 3, [(2, 1, cert_2), (3, 3, cert_3), (367, 1, cert_367)]⟩
def cert_19841 : Cert := ⟨19841, 3, [(2, 7, cert_2), (5, 1, cert_5), (31, 1, cert_31)]⟩
def cert_19843 : Cert := ⟨19843, 19, [(2, 1, cert_2), (3, 1, cert_3), (3307, 1, cert_3307)]⟩
def cert_19861 : Cert := ⟨19861, 11, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (331, 1, cert_331)]⟩
def cert_19867 : Cert := ⟨19867, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (43, 1, cert_43)]⟩
def cert_19889 : Cert := ⟨19889, 3, [(2, 4, cert_2), (11, 1, cert_11), (113, 1, cert_113)]⟩
def cert_19891 : Cert := ⟨19891, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_19913 : Cert := ⟨19913, 3, [(2, 3, cert_2), (19, 1, cert_19), (131, 1, cert_131)]⟩
def cert_19919 : Cert := ⟨19919, 7, [(2, 1, cert_2), (23, 1, cert_23), (433, 1, cert_433)]⟩
def cert_19927 : Cert := ⟨19927, 6, [(2, 1, cert_2), (3, 5, cert_3), (41, 1, cert_41)]⟩
def cert_19937 : Cert := ⟨19937, 3, [(2, 5, cert_2), (7, 1, cert_7), (89, 1, cert_89)]⟩
def cert_19949 : Cert := ⟨19949, 2, [(2, 2, cert_2), (4987, 1, cert_4987)]⟩
def cert_19961 : Cert := ⟨19961, 6, [(2, 3, cert_2), (5, 1, cert_5), (499, 1, cert_499)]⟩
def cert_19963 : Cert := ⟨19963, 2, [(2, 1, cert_2), (3, 2, cert_3), (1109, 1, cert_1109)]⟩
def cert_19973 : Cert := ⟨19973, 2, [(2, 2, cert_2), (4993, 1, cert_4993)]⟩
def cert_19979 : Cert := ⟨19979, 2, [(2, 1, cert_2), (7, 1, cert_7), (1427, 1, cert_1427)]⟩
def cert_19991 : Cert := ⟨19991, 11, [(2, 1, cert_2), (5, 1, cert_5), (1999, 1, cert_1999)]⟩
def cert_19993 : Cert := ⟨19993, 10, [(2, 3, cert_2), (3, 1, cert_3), (7, 2, cert_7), (17, 1, cert_17)]⟩
def cert_19997 : Cert := ⟨19997, 2, [(2, 2, cert_2), (4999, 1, cert_4999)]⟩
def cert_20011 : Cert := ⟨20011, 12, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (29, 1, cert_29)]⟩
def cert_20021 : Cert := ⟨20021, 3, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (11, 1, cert_11), (13, 1, cert_13)]⟩
def cert_20023 : Cert := ⟨20023, 3, [(2, 1, cert_2), (3, 1, cert_3), (47, 1, cert_47), (71, 1, cert_71)]⟩
def cert_20029 : Cert := ⟨20029, 2, [(2, 2, cert_2), (3, 1, cert_3), (1669, 1, cert_1669)]⟩
def cert_20047 : Cert := ⟨20047, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (257, 1, cert_257)]⟩
def cert_20051 : Cert := ⟨20051, 2, [(2, 1, cert_2), (5, 2, cert_5), (401, 1, cert_401)]⟩
def cert_20063 : Cert := ⟨20063, 5, [(2, 1, cert_2), (7, 1, cert_7), (1433, 1, cert_1433)]⟩
def cert_20071 : Cert := ⟨20071, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (223, 1, cert_223)]⟩
def cert_20089 : Cert := ⟨20089, 7, [(2, 3, cert_2), (3, 4, cert_3), (31, 1, cert_31)]⟩
def cert_20101 : Cert := ⟨20101, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (67, 1, cert_67)]⟩
def cert_20107 : Cert := ⟨20107, 2, [(2, 1, cert_2), (3, 2, cert_3), (1117, 1, cert_1117)]⟩
def cert_20113 : Cert := ⟨20113, 10, [(2, 4, cert_2), (3, 1, cert_3), (419, 1, cert_419)]⟩
def cert_20117 : Cert := ⟨20117, 2, [(2, 2, cert_2), (47, 1, cert_47), (107, 1, cert_107)]⟩
def cert_20123 : Cert := ⟨20123, 2, [(2, 1, cert_2), (10061, 1, cert_10061)]⟩
def cert_20129 : Cert := ⟨20129, 3, [(2, 5, cert_2), (17, 1, cert_17), (37, 1, cert_37)]⟩
def cert_20143 : Cert := ⟨20143, 5, [(2, 1, cert_2), (3, 3, cert_3), (373, 1, cert_373)]⟩
def cert_20147 : Cert := ⟨20147, 6, [(2, 1, cert_2), (7, 1, cert_7), (1439, 1, cert_1439)]⟩
def cert_20149 : Cert := ⟨20149, 2, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (73, 1, cert_73)]⟩
def cert_20161 : Cert := ⟨20161, 13, [(2, 6, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7)]⟩
def cert_20173 : Cert := ⟨20173, 2, [(2, 2, cert_2), (3, 1, cert_3), (41, 2, cert_41)]⟩
def cert_20177 : Cert := ⟨20177, 3, [(2, 4, cert_2), (13, 1, cert_13), (97, 1, cert_97)]⟩
def cert_20183 : Cert := ⟨20183, 5, [(2, 1, cert_2), (10091, 1, cert_10091)]⟩
def cert_20201 : Cert := ⟨20201, 6, [(2, 3, cert_2), (5, 2, cert_5), (101, 1, cert_101)]⟩
def cert_20219 : Cert := ⟨20219, 2, [(2, 1, cert_2), (11, 1, cert_11), (919, 1, cert_919)]⟩
def cert_20231 : Cert := ⟨20231, 29, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (17, 2, cert_17)]⟩
def cert_20233 : Cert := ⟨20233, 5, [(2, 3, cert_2), (3, 2, cert_3), (281, 1, cert_281)]⟩
def cert_20249 : Cert := ⟨20249, 3, [(2, 3, cert_2), (2531, 1, cert_2531)]⟩
def cert_20261 : Cert := ⟨20261, 2, [(2, 2, cert_2), (5, 1, cert_5), (1013, 1, cert_1013)]⟩
def cert_20269 : Cert := ⟨20269, 2, [(2, 2, cert_2), (3, 2, cert_3), (563, 1, cert_563)]⟩
def cert_20287 : Cert := ⟨20287, 5, [(2, 1, cert_2), (3, 2, cert_3), (7, 2, cert_7), (23, 1, cert_23)]⟩
def cert_20297 : Cert := ⟨20297, 3, [(2, 3, cert_2), (43, 1, cert_43), (59, 1, cert_59)]⟩
def cert_20323 : Cert := ⟨20323, 2, [(2, 1, cert_2), (3, 2, cert_3), (1129, 1, cert_1129)]⟩
def cert_20327 : Cert := ⟨20327, 5, [(2, 1, cert_2), (10163, 1, cert_10163)]⟩
def cert_20333 : Cert := ⟨20333, 3, [(2, 2, cert_2), (13, 1, cert_13), (17, 1, cert_17), (23, 1, cert_23)]⟩
def cert_20341 : Cert := ⟨20341, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (113, 1, cert_113)]⟩
def cert_20347 : Cert := ⟨20347, 3, [(2, 1, cert_2), (3, 1, cert_3), (3391, 1, cert_3391)]⟩
def cert_20353 : Cert := ⟨20353, 5, [(2, 7, cert_2), (3, 1, cert_3), (53, 1, cert_53)]⟩
def cert_20357 : Cert := ⟨20357, 2, [(2, 2, cert_2), (7, 1, cert_7), (727, 1, cert_727)]⟩
def cert_20359 : Cert := ⟨20359, 11, [(2, 1, cert_2), (3, 3, cert_3), (13, 1, cert_13), (29, 1, cert_29)]⟩
def cert_20369 : Cert := ⟨20369, 3, [(2, 4, cert_2), (19, 1, cert_19), (67, 1, cert_67)]⟩
def cert_20393 : Cert := ⟨20393, 3, [(2, 3, cert_2), (2549, 1, cert_2549)]⟩
def cert_20399 : Cert := ⟨20399, 7, [(2, 1, cert_2), (7, 1, cert_7), (31, 1, cert_31), (47, 1, cert_47)]⟩
def cert_20407 : Cert := ⟨20407, 5, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (179, 1, cert_179)]⟩
def cert_20411 : Cert := ⟨20411, 6, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (157, 1, cert_157)]⟩
def cert_20431 : Cert := ⟨20431, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (227, 1, cert_227)]⟩
def cert_20441 : Cert := ⟨20441, 3, [(2, 3, cert_2), (5, 1, cert_5), (7, 1, cert_7), (73, 1, cert_73)]⟩
def cert_20443 : Cert := ⟨20443, 2, [(2, 1, cert_2), (3, 1, cert_3), (3407, 1, cert_3407)]⟩
def cert_20477 : Cert := ⟨20477, 2, [(2, 2, cert_2), (5119, 1, cert_5119)]⟩
def cert_20479 : Cert := ⟨20479, 3, [(2, 1, cert_2), (3, 1, cert_3), (3413, 1, cert_3413)]⟩
def cert_20483 : Cert := ⟨20483, 5, [(2, 1, cert_2), (7, 2, cert_7), (11, 1, cert_11), (19, 1, cert_19)]⟩
def cert_20507 : Cert := ⟨20507, 2, [(2, 1, cert_2), (10253, 1, cert_10253)]⟩
def cert_20509 : Cert := ⟨20509, 2, [(2, 2, cert_2), (3, 1, cert_3), (1709, 1, cert_1709)]⟩
def cert_20521 : Cert := ⟨20521, 11, [(2, 3, cert_2), (3, 3, cert_3), (5, 1, cert_5), (19, 1, cert_19)]⟩
def cert_20533 : Cert := ⟨20533, 2, [(2, 2, cert_2), (3, 1, cert_3), (29, 1, cert_29), (59, 1, cert_59)]⟩
def cert_20543 : Cert := ⟨20543, 5, [(2, 1, cert_2), (10271, 1, cert_10271)]⟩
def cert_20549 : Cert := ⟨20549, 2, [(2, 2, cert_2), (11, 1, cert_11), (467, 1, cert_467)]⟩
def cert_20551 : Cert := ⟨20551, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (137, 1, cert_137)]⟩
def cert_20563 : Cert := ⟨20563, 3, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (149, 1, cert_149)]⟩
def cert_20593 : Cert := ⟨20593, 5, [(2, 4, cert_2), (3, 2, cert_3), (11, 1, cert_11), (13, 1, cert_13)]⟩
def cert_20599 : Cert := ⟨20599, 3, [(2, 1, cert_2), (3, 1, cert_3), (3433, 1, cert_3433)]⟩
def cert_20611 : Cert := ⟨20611, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (229, 1, cert_229)]⟩
def cert_20627 : Cert := ⟨20627, 2, [(2, 1, cert_2), (10313, 1, cert_10313)]⟩
def cert_20639 : Cert := ⟨20639, 11, [(2, 1, cert_2), (17, 1, cert_17), (607, 1, cert_607)]⟩
def cert_20641 : Cert := ⟨20641, 7, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (43, 1, cert_43)]⟩
def cert_20663 : Cert := ⟨20663, 5, [(2, 1, cert_2), (10331, 1, cert_10331)]⟩
def cert_20681 : Cert := ⟨20681, 3, [(2, 3, cert_2), (5, 1, cert_5), (11, 1, cert_11), (47, 1, cert_47)]⟩
def cert_20693 : Cert := ⟨20693, 2, [(2, 2, cert_2), (7, 1, cert_7), (739, 1, cert_739)]⟩
def cert_20717 : Cert := ⟨20717, 2, [(2, 2, cert_2), (5179, 1, cert_5179)]⟩
def cert_20719 : Cert := ⟨20719, 3, [(2, 1, cert_2), (3, 2, cert_3), (1151, 1, cert_1151)]⟩
def cert_20731 : Cert := ⟨20731, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (691, 1, cert_691)]⟩
def cert_20743 : Cert := ⟨20743, 5, [(2, 1, cert_2), (3, 1, cert_3), (3457, 1, cert_3457)]⟩
def cert_20747 : Cert := ⟨20747, 5, [(2, 1, cert_2), (11, 1, cert_11), (23, 1, cert_23), (41, 1, cert_41)]⟩
def cert_20749 : Cert := ⟨20749, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_20753 : Cert := ⟨20753, 3, [(2, 4, cert_2), (1297, 1, cert_1297)]⟩
def cert_20759 : Cert := ⟨20759, 7, [(2, 1, cert_2), (97, 1, cert_97), (107, 1, cert_107)]⟩
def cert_20771 : Cert := ⟨20771, 2, [(2, 1, cert_2), (5, 1, cert_5), (31, 1, cert_31), (67, 1, cert_67)]⟩
def cert_20773 : Cert := ⟨20773, 2, [(2, 2, cert_2), (3, 2, cert_3), (577, 1, cert_577)]⟩
def cert_20789 : Cert := ⟨20789, 2, [(2, 2, cert_2), (5197, 1, cert_5197)]⟩
def cert_20807 : Cert := ⟨20807, 5, [(2, 1, cert_2), (101, 1, cert_101), (103, 1, cert_103)]⟩
def cert_20809 : Cert := ⟨20809, 7, [(2, 3, cert_2), (3, 2, cert_3), (17, 2, cert_17)]⟩
def cert_20849 : Cert := ⟨20849, 3, [(2, 4, cert_2), (1303, 1, cert_1303)]⟩
def cert_20857 : Cert := ⟨20857, 10, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (79, 1, cert_79)]⟩
def cert_20873 : Cert := ⟨20873, 3, [(2, 3, cert_2), (2609, 1, cert_2609)]⟩
def cert_20879 : Cert := ⟨20879, 11, [(2, 1, cert_2), (11, 1, cert_11), (13, 1, cert_13), (73, 1, cert_73)]⟩
def cert_20887 : Cert := ⟨20887, 3, [(2, 1, cert_2), (3, 1, cert_3), (59, 2, cert_59)]⟩
def cert_20897 : Cert := ⟨20897, 3, [(2, 5, cert_2), (653, 1, cert_653)]⟩
def cert_20899 : Cert := ⟨20899, 2, [(2, 1, cert_2), (3, 5, cert_3), (43, 1, cert_43)]⟩
def cert_20903 : Cert := ⟨20903, 5, [(2, 1, cert_2), (7, 1, cert_7), (1493, 1, cert_1493)]⟩
def cert_20921 : Cert := ⟨20921, 3, [(2, 3, cert_2), (5, 1, cert_5), (523, 1, cert_523)]⟩
def cert_20929 : Cert := ⟨20929, 7, [(2, 6, cert_2), (3, 1, cert_3), (109, 1, cert_109)]⟩
def cert_20939 : Cert := ⟨20939, 2, [(2, 1, cert_2), (19, 2, cert_19), (29, 1, cert_29)]⟩
def cert_20947 : Cert := ⟨20947, 3, [(2, 1, cert_2), (3, 1, cert_3), (3491, 1, cert_3491)]⟩
def cert_20959 : Cert := ⟨20959, 7, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (499, 1, cert_499)]⟩
def cert_20963 : Cert := ⟨20963, 2, [(2, 1, cert_2), (47, 1, cert_47), (223, 1, cert_223)]⟩
def cert_20981 : Cert := ⟨20981, 2, [(2, 2, cert_2), (5, 1, cert_5), (1049, 1, cert_1049)]⟩
def cert_20983 : Cert := ⟨20983, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (269, 1, cert_269)]⟩
def cert_21001 : Cert := ⟨21001, 11, [(2, 3, cert_2), (3, 1, cert_3), (5, 3, cert_5), (7, 1, cert_7)]⟩
def cert_21011 : Cert := ⟨21011, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (191, 1, cert_191)]⟩
def cert_21013 : Cert := ⟨21013, 2, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (103, 1, cert_103)]⟩
def cert_21017 : Cert := ⟨21017, 3, [(2, 3, cert_2), (37, 1, cert_37), (71, 1, cert_71)]⟩
def cert_21019 : Cert := ⟨21019, 2, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (113, 1, cert_113)]⟩
def cert_21023 : Cert := ⟨21023, 5, [(2, 1, cert_2), (23, 1, cert_23), (457, 1, cert_457)]⟩
def cert_21031 : Cert := ⟨21031, 12, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (701, 1, cert_701)]⟩
def cert_21059 : Cert := ⟨21059, 2, [(2, 1, cert_2), (10529, 1, cert_10529)]⟩
def cert_21061 : Cert := ⟨21061, 7, [(2, 2, cert_2), (3, 4, cert_3), (5, 1, cert_5), (13, 1, cert_13)]⟩
def cert_21067 : Cert := ⟨21067, 2, [(2, 1, cert_2), (3, 1, cert_3), (3511, 1, cert_3511)]⟩
def cert_21089 : Cert := ⟨21089, 3, [(2, 5, cert_2), (659, 1, cert_659)]⟩
def cert_21101 : Cert := ⟨21101, 2, [(2, 2, cert_2), (5, 2, cert_5), (211, 1, cert_211)]⟩
def cert_21107 : Cert := ⟨21107, 2, [(2, 1, cert_2), (61, 1, cert_61), (173, 1, cert_173)]⟩
def cert_21121 : Cert := ⟨21121, 19, [(2, 7, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11)]⟩
def cert_21139 : Cert := ⟨21139, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (271, 1, cert_271)]⟩
def cert_21143 : Cert := ⟨21143, 10, [(2, 1, cert_2), (11, 1, cert_11), (31, 2, cert_31)]⟩
def cert_21149 : Cert := ⟨21149, 3, [(2, 2, cert_2), (17, 1, cert_17), (311, 1, cert_311)]⟩
def cert_21157 : Cert := ⟨21157, 2, [(2, 2, cert_2), (3, 1, cert_3), (41, 1, cert_41), (43, 1, cert_43)]⟩
def cert_21163 : Cert := ⟨21163, 2, [(2, 1, cert_2), (3, 1, cert_3), (3527, 1, cert_3527)]⟩
def cert_21169 : Cert := ⟨21169, 13, [(2, 4, cert_2), (3, 3, cert_3), (7, 2, cert_7)]⟩
def cert_21179 : Cert := ⟨21179, 2, [(2, 1, cert_2), (10589, 1, cert_10589)]⟩
def cert_21187 : Cert := ⟨21187, 2, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (107, 1, cert_107)]⟩
def cert_21191 : Cert := ⟨21191, 7, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (163, 1, cert_163)]⟩
def cert_21193 : Cert := ⟨21193, 11, [(2, 3, cert_2), (3, 1, cert_3), (883, 1, cert_883)]⟩
def cert_21211 : Cert := ⟨21211, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (101, 1, cert_101)]⟩
def cert_21221 : Cert := ⟨21221, 2, [(2, 2, cert_2), (5, 1, cert_5), (1061, 1, cert_1061)]⟩
def cert_21227 : Cert := ⟨21227, 2, [(2, 1, cert_2), (10613, 1, cert_10613)]⟩
def cert_21247 : Cert := ⟨21247, 3, [(2, 1, cert_2), (3, 1, cert_3), (3541, 1, cert_3541)]⟩
def cert_21269 : Cert := ⟨21269, 2, [(2, 2, cert_2), (13, 1, cert_13), (409, 1, cert_409)]⟩
def cert_21277 : Cert := ⟨21277, 6, [(2, 2, cert_2), (3, 3, cert_3), (197, 1, cert_197)]⟩
def cert_21283 : Cert := ⟨21283, 11, [(2, 1, cert_2), (3, 1, cert_3), (3547, 1, cert_3547)]⟩
def cert_21313 : Cert := ⟨21313, 5, [(2, 6, cert_2), (3, 2, cert_3), (37, 1, cert_37)]⟩
def cert_21317 : Cert := ⟨21317, 2, [(2, 2, cert_2), (73, 2, cert_73)]⟩
def cert_21319 : Cert := ⟨21319, 14, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_21323 : Cert := ⟨21323, 5, [(2, 1, cert_2), (7, 1, cert_7), (1523, 1, cert_1523)]⟩
def cert_21341 : Cert := ⟨21341, 2, [(2, 2, cert_2), (5, 1, cert_5), (11, 1, cert_11), (97, 1, cert_97)]⟩
def cert_21347 : Cert := ⟨21347, 2, [(2, 1, cert_2), (13, 1, cert_13), (821, 1, cert_821)]⟩
def cert_21377 : Cert := ⟨21377, 3, [(2, 7, cert_2), (167, 1, cert_167)]⟩
def cert_21379 : Cert := ⟨21379, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (509, 1, cert_509)]⟩
def cert_21383 : Cert := ⟨21383, 5, [(2, 1, cert_2), (10691, 1, cert_10691)]⟩
def cert_21391 : Cert := ⟨21391, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (31, 1, cert_31)]⟩
def cert_21397 : Cert := ⟨21397, 2, [(2, 2, cert_2), (3, 1, cert_3), (1783, 1, cert_1783)]⟩
def cert_21401 : Cert := ⟨21401, 3, [(2, 3, cert_2), (5, 2, cert_5), (107, 1, cert_107)]⟩
def cert_21407 : Cert := ⟨21407, 5, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (139, 1, cert_139)]⟩
def cert_21419 : Cert := ⟨21419, 2, [(2, 1, cert_2), (10709, 1, cert_10709)]⟩
def cert_21433 : Cert := ⟨21433, 5, [(2, 3, cert_2), (3, 1, cert_3), (19, 1, cert_19), (47, 1, cert_47)]⟩
def cert_21467 : Cert := ⟨21467, 2, [(2, 1, cert_2), (10733, 1, cert_10733)]⟩
def cert_21481 : Cert := ⟨21481, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (179, 1, cert_179)]⟩
def cert_21487 : Cert := ⟨21487, 3, [(2, 1, cert_2), (3, 1, cert_3), (3581, 1, cert_3581)]⟩
def cert_21491 : Cert := ⟨21491, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (307, 1, cert_307)]⟩
def cert_21493 : Cert := ⟨21493, 2, [(2, 2, cert_2), (3, 3, cert_3), (199, 1, cert_199)]⟩
def cert_21499 : Cert := ⟨21499, 3, [(2, 1, cert_2), (3, 1, cert_3), (3583, 1, cert_3583)]⟩
def cert_21503 : Cert := ⟨21503, 5, [(2, 1, cert_2), (13, 1, cert_13), (827, 1, cert_827)]⟩
def cert_21517 : Cert := ⟨21517, 5, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (163, 1, cert_163)]⟩
def cert_21521 : Cert := ⟨21521, 3, [(2, 4, cert_2), (5, 1, cert_5), (269, 1, cert_269)]⟩
def cert_21523 : Cert := ⟨21523, 2, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (211, 1, cert_211)]⟩
def cert_21529 : Cert := ⟨21529, 11, [(2, 3, cert_2), (3, 2, cert_3), (13, 1, cert_13), (23, 1, cert_23)]⟩
def cert_21557 : Cert := ⟨21557, 2, [(2, 2, cert_2), (17, 1, cert_17), (317, 1, cert_317)]⟩
def cert_21559 : Cert := ⟨21559, 15, [(2, 1, cert_2), (3, 1, cert_3), (3593, 1, cert_3593)]⟩
def cert_21563 : Cert := ⟨21563, 2, [(2, 1, cert_2), (10781, 1, cert_10781)]⟩
def cert_21569 : Cert := ⟨21569, 3, [(2, 6, cert_2), (337, 1, cert_337)]⟩
def cert_21577 : Cert := ⟨21577, 5, [(2, 3, cert_2), (3, 1, cert_3), (29, 1, cert_29), (31, 1, cert_31)]⟩
def cert_21587 : Cert := ⟨21587, 2, [(2, 1, cert_2), (43, 1, cert_43), (251, 1, cert_251)]⟩
def cert_21589 : Cert := ⟨21589, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (257, 1, cert_257)]⟩
def cert_21599 : Cert := ⟨21599, 7, [(2, 1, cert_2), (10799, 1, cert_10799)]⟩
def cert_21601 : Cert := ⟨21601, 7, [(2, 5, cert_2), (3, 3, cert_3), (5, 2, cert_5)]⟩
def cert_21611 : Cert := ⟨21611, 2, [(2, 1, cert_2), (5, 1, cert_5), (2161, 1, cert_2161)]⟩
def cert_21613 : Cert := ⟨21613, 2, [(2, 2, cert_2), (3, 1, cert_3), (1801, 1, cert_1801)]⟩
def cert_21617 : Cert := ⟨21617, 3, [(2, 4, cert_2), (7, 1, cert_7), (193, 1, cert_193)]⟩
def cert_21647 : Cert := ⟨21647, 5, [(2, 1, cert_2), (79, 1, cert_79), (137, 1, cert_137)]⟩
def cert_21649 : Cert := ⟨21649, 14, [(2, 4, cert_2), (3, 1, cert_3), (11, 1, cert_11), (41, 1, cert_41)]⟩
def cert_21661 : Cert := ⟨21661, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 2, cert_19)]⟩
def cert_21673 : Cert := ⟨21673, 10, [(2, 3, cert_2), (3, 2, cert_3), (7, 1, cert_7), (43, 1, cert_43)]⟩
def cert_21683 : Cert := ⟨21683, 2, [(2, 1, cert_2), (37, 1, cert_37), (293, 1, cert_293)]⟩
def cert_21701 : Cert := ⟨21701, 2, [(2, 2, cert_2), (5, 2, cert_5), (7, 1, cert_7), (31, 1, cert_31)]⟩
def cert_21713 : Cert := ⟨21713, 3, [(2, 4, cert_2), (23, 1, cert_23), (59, 1, cert_59)]⟩
def cert_21727 : Cert := ⟨21727, 3, [(2, 1, cert_2), (3, 2, cert_3), (17, 1, cert_17), (71, 1, cert_71)]⟩
def cert_21737 : Cert := ⟨21737, 6, [(2, 3, cert_2), (11, 1, cert_11), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_21739 : Cert := ⟨21739, 2, [(2, 1, cert_2), (3, 1, cert_3), (3623, 1, cert_3623)]⟩
def cert_21751 : Cert := ⟨21751, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 3, cert_5), (29, 1, cert_29)]⟩
def cert_21757 : Cert := ⟨21757, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 2, cert_7), (37, 1, cert_37)]⟩
def cert_21767 : Cert := ⟨21767, 5, [(2, 1, cert_2), (10883, 1, cert_10883)]⟩
def cert_21773 : Cert := ⟨21773, 2, [(2, 2, cert_2), (5443, 1, cert_5443)]⟩
def cert_21787 : Cert := ⟨21787, 23, [(2, 1, cert_2), (3, 1, cert_3), (3631, 1, cert_3631)]⟩
def cert_21799 : Cert := ⟨21799, 7, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (173, 1, cert_173)]⟩
def cert_21803 : Cert := ⟨21803, 2, [(2, 1, cert_2), (11, 1, cert_11), (991, 1, cert_991)]⟩
def cert_21817 : Cert := ⟨21817, 7, [(2, 3, cert_2), (3, 3, cert_3), (101, 1, cert_101)]⟩
def cert_21821 : Cert := ⟨21821, 2, [(2, 2, cert_2), (5, 1, cert_5), (1091, 1, cert_1091)]⟩
def cert_21839 : Cert := ⟨21839, 11, [(2, 1, cert_2), (61, 1, cert_61), (179, 1, cert_179)]⟩
def cert_21841 : Cert := ⟨21841, 11, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_21851 : Cert := ⟨21851, 6, [(2, 1, cert_2), (5, 2, cert_5), (19, 1, cert_19), (23, 1, cert_23)]⟩
def cert_21859 : Cert := ⟨21859, 2, [(2, 1, cert_2), (3, 1, cert_3), (3643, 1, cert_3643)]⟩
def cert_21863 : Cert := ⟨21863, 5, [(2, 1, cert_2), (17, 1, cert_17), (643, 1, cert_643)]⟩
def cert_21871 : Cert := ⟨21871, 6, [(2, 1, cert_2), (3, 7, cert_3), (5, 1, cert_5)]⟩
def cert_21881 : Cert := ⟨21881, 3, [(2, 3, cert_2), (5, 1, cert_5), (547, 1, cert_547)]⟩
def cert_21893 : Cert := ⟨21893, 2, [(2, 2, cert_2), (13, 1, cert_13), (421, 1, cert_421)]⟩
def cert_21911 : Cert := ⟨21911, 13, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (313, 1, cert_313)]⟩
def cert_21929 : Cert := ⟨21929, 3, [(2, 3, cert_2), (2741, 1, cert_2741)]⟩
def cert_21937 : Cert := ⟨21937, 7, [(2, 4, cert_2), (3, 1, cert_3), (457, 1, cert_457)]⟩
def cert_21943 : Cert := ⟨21943, 5, [(2, 1, cert_2), (3, 2, cert_3), (23, 1, cert_23), (53, 1, cert_53)]⟩
def cert_21961 : Cert := ⟨21961, 17, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (61, 1, cert_61)]⟩
def cert_21977 : Cert := ⟨21977, 3, [(2, 3, cert_2), (41, 1, cert_41), (67, 1, cert_67)]⟩
def cert_21991 : Cert := ⟨21991, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (733, 1, cert_733)]⟩
def cert_21997 : Cert := ⟨21997, 7, [(2, 2, cert_2), (3, 2, cert_3), (13, 1, cert_13), (47, 1, cert_47)]⟩
def cert_22003 : Cert := ⟨22003, 2, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (193, 1, cert_193)]⟩
def cert_22013 : Cert := ⟨22013, 2, [(2, 2, cert_2), (5503, 1, cert_5503)]⟩
def cert_22027 : Cert := ⟨22027, 3, [(2, 1, cert_2), (3, 1, cert_3), (3671, 1, cert_3671)]⟩
def cert_22031 : Cert := ⟨22031, 7, [(2, 1, cert_2), (5, 1, cert_5), (2203, 1, cert_2203)]⟩
def cert_22037 : Cert := ⟨22037, 2, [(2, 2, cert_2), (7, 1, cert_7), (787, 1, cert_787)]⟩
def cert_22039 : Cert := ⟨22039, 6, [(2, 1, cert_2), (3, 1, cert_3), (3673, 1, cert_3673)]⟩
def cert_22051 : Cert := ⟨22051, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 2, cert_5), (7, 2, cert_7)]⟩
def cert_22063 : Cert := ⟨22063, 5, [(2, 1, cert_2), (3, 1, cert_3), (3677, 1, cert_3677)]⟩
def cert_22067 : Cert := ⟨22067, 2, [(2, 1, cert_2), (11, 1, cert_11), (17, 1, cert_17), (59, 1, cert_59)]⟩
def cert_22073 : Cert := ⟨22073, 3, [(2, 3, cert_2), (31, 1, cert_31), (89, 1, cert_89)]⟩
def cert_22079 : Cert := ⟨22079, 7, [(2, 1, cert_2), (7, 1, cert_7), (19, 1, cert_19), (83, 1, cert_83)]⟩
def cert_22091 : Cert := ⟨22091, 2, [(2, 1, cert_2), (5, 1, cert_5), (47, 2, cert_47)]⟩
def cert_22093 : Cert := ⟨22093, 6, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (263, 1, cert_263)]⟩
def cert_22109 : Cert := ⟨22109, 2, [(2, 2, cert_2), (5527, 1, cert_5527)]⟩
def cert_22111 : Cert := ⟨22111, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (67, 1, cert_67)]⟩
def cert_22123 : Cert := ⟨22123, 2, [(2, 1, cert_2), (3, 2, cert_3), (1229, 1, cert_1229)]⟩
def cert_22129 : Cert := ⟨22129, 19, [(2, 4, cert_2), (3, 1, cert_3), (461, 1, cert_461)]⟩
def cert_22133 : Cert := ⟨22133, 2, [(2, 2, cert_2), (11, 1, cert_11), (503, 1, cert_503)]⟩
def cert_22147 : Cert := ⟨22147, 5, [(2, 1, cert_2), (3, 1, cert_3), (3691, 1, cert_3691)]⟩
def cert_22153 : Cert := ⟨22153, 5, [(2, 3, cert_2), (3, 1, cert_3), (13, 1, cert_13), (71, 1, cert_71)]⟩
def cert_22157 : Cert := ⟨22157, 2, [(2, 2, cert_2), (29, 1, cert_29), (191, 1, cert_191)]⟩
def cert_22159 : Cert := ⟨22159, 6, [(2, 1, cert_2), (3, 2, cert_3), (1231, 1, cert_1231)]⟩
def cert_22171 : Cert := ⟨22171, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (739, 1, cert_739)]⟩
def cert_22189 : Cert := ⟨22189, 2, [(2, 2, cert_2), (3, 1, cert_3), (43, 2, cert_43)]⟩
def cert_22193 : Cert := ⟨22193, 3, [(2, 4, cert_2), (19, 1, cert_19), (73, 1, cert_73)]⟩
def cert_22229 : Cert := ⟨22229, 2, [(2, 2, cert_2), (5557, 1, cert_5557)]⟩
def cert_22247 : Cert := ⟨22247, 5, [(2, 1, cert_2), (7, 2, cert_7), (227, 1, cert_227)]⟩
def cert_22259 : Cert := ⟨22259, 2, [(2, 1, cert_2), (31, 1, cert_31), (359, 1, cert_359)]⟩
def cert_22271 : Cert := ⟨22271, 7, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (131, 1, cert_131)]⟩
def cert_22273 : Cert := ⟨22273, 5, [(2, 8, cert_2), (3, 1, cert_3), (29, 1, cert_29)]⟩
def cert_22277 : Cert := ⟨22277, 2, [(2, 2, cert_2), (5569, 1, cert_5569)]⟩
def cert_22279 : Cert := ⟨22279, 3, [(2, 1, cert_2), (3, 1, cert_3), (47, 1, cert_47), (79, 1, cert_79)]⟩
def cert_22283 : Cert := ⟨22283, 2, [(2, 1, cert_2), (13, 1, cert_13), (857, 1, cert_857)]⟩
def cert_22291 : Cert := ⟨22291, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (743, 1, cert_743)]⟩
def cert_22303 : Cert := ⟨22303, 6, [(2, 1, cert_2), (3, 3, cert_3), (7, 1, cert_7), (59, 1, cert_59)]⟩
def cert_22307 : Cert := ⟨22307, 2, [(2, 1, cert_2), (19, 1, cert_19), (587, 1, cert_587)]⟩
def cert_22343 : Cert := ⟨22343, 5, [(2, 1, cert_2), (11171, 1, cert_11171)]⟩
def cert_22349 : Cert := ⟨22349, 2, [(2, 2, cert_2), (37, 1, cert_37), (151, 1, cert_151)]⟩
def cert_22367 : Cert := ⟨22367, 5, [(2, 1, cert_2), (53, 1, cert_53), (211, 1, cert_211)]⟩
def cert_22369 : Cert := ⟨22369, 11, [(2, 5, cert_2), (3, 1, cert_3), (233, 1, cert_233)]⟩
def cert_22381 : Cert := ⟨22381, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (373, 1, cert_373)]⟩
def cert_22391 : Cert := ⟨22391, 13, [(2, 1, cert_2), (5, 1, cert_5), (2239, 1, cert_2239)]⟩
def cert_22397 : Cert := ⟨22397, 2, [(2, 2, cert_2), (11, 1, cert_11), (509, 1, cert_509)]⟩
def cert_22409 : Cert := ⟨22409, 3, [(2, 3, cert_2), (2801, 1, cert_2801)]⟩
def cert_22433 : Cert := ⟨22433, 3, [(2, 5, cert_2), (701, 1, cert_701)]⟩
def cert_22441 : Cert := ⟨22441, 14, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_22447 : Cert := ⟨22447, 3, [(2, 1, cert_2), (3, 2, cert_3), (29, 1, cert_29), (43, 1, cert_43)]⟩
def cert_22453 : Cert := ⟨22453, 5, [(2, 2, cert_2), (3, 1, cert_3), (1871, 1, cert_1871)]⟩
def cert_22469 : Cert := ⟨22469, 2, [(2, 2, cert_2), (41, 1, cert_41), (137, 1, cert_137)]⟩
def cert_22481 : Cert := ⟨22481, 3, [(2, 4, cert_2), (5, 1, cert_5), (281, 1, cert_281)]⟩
def cert_22483 : Cert := ⟨22483, 2, [(2, 1, cert_2), (3, 2, cert_3), (1249, 1, cert_1249)]⟩
def cert_22501 : Cert := ⟨22501, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 4, cert_5)]⟩
def cert_22511 : Cert := ⟨22511, 11, [(2, 1, cert_2), (5, 1, cert_5), (2251, 1, cert_2251)]⟩
def cert_22531 : Cert := ⟨22531, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (751, 1, cert_751)]⟩
def cert_22541 : Cert := ⟨22541, 3, [(2, 2, cert_2), (5, 1, cert_5), (7, 2, cert_7), (23, 1, cert_23)]⟩
def cert_22543 : Cert := ⟨22543, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (17, 2, cert_17)]⟩
def cert_22549 : Cert := ⟨22549, 2, [(2, 2, cert_2), (3, 1, cert_3), (1879, 1, cert_1879)]⟩
def cert_22567 : Cert := ⟨22567, 3, [(2, 1, cert_2), (3, 1, cert_3), (3761, 1, cert_3761)]⟩
def cert_22571 : Cert := ⟨22571, 6, [(2, 1, cert_2), (5, 1, cert_5), (37, 1, cert_37), (61, 1, cert_61)]⟩
def cert_22573 : Cert := ⟨22573, 6, [(2, 2, cert_2), (3, 3, cert_3), (11, 1, cert_11), (19, 1, cert_19)]⟩
def cert_22613 : Cert := ⟨22613, 2, [(2, 2, cert_2), (5653, 1, cert_5653)]⟩
def cert_22619 : Cert := ⟨22619, 2, [(2, 1, cert_2), (43, 1, cert_43), (263, 1, cert_263)]⟩
def cert_22621 : Cert := ⟨22621, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (29, 1, cert_29)]⟩
def cert_22637 : Cert := ⟨22637, 2, [(2, 2, cert_2), (5659, 1, cert_5659)]⟩
def cert_22639 : Cert := ⟨22639, 6, [(2, 1, cert_2), (3, 1, cert_3), (7, 3, cert_7), (11, 1, cert_11)]⟩
def cert_22643 : Cert := ⟨22643, 2, [(2, 1, cert_2), (11321, 1, cert_11321)]⟩
def cert_22651 : Cert := ⟨22651, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (151, 1, cert_151)]⟩
def cert_22669 : Cert := ⟨22669, 2, [(2, 2, cert_2), (3, 1, cert_3), (1889, 1, cert_1889)]⟩
def cert_22679 : Cert := ⟨22679, 13, [(2, 1, cert_2), (17, 1, cert_17), (23, 1, cert_23), (29, 1, cert_29)]⟩
def cert_22691 : Cert := ⟨22691, 2, [(2, 1, cert_2), (5, 1, cert_5), (2269, 1, cert_2269)]⟩
def cert_22697 : Cert := ⟨22697, 3, [(2, 3, cert_2), (2837, 1, cert_2837)]⟩
def cert_22699 : Cert := ⟨22699, 12, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (97, 1, cert_97)]⟩
def cert_22709 : Cert := ⟨22709, 2, [(2, 2, cert_2), (7, 1, cert_7), (811, 1, cert_811)]⟩
def cert_22717 : Cert := ⟨22717, 2, [(2, 2, cert_2), (3, 2, cert_3), (631, 1, cert_631)]⟩
def cert_22721 : Cert := ⟨22721, 3, [(2, 6, cert_2), (5, 1, cert_5), (71, 1, cert_71)]⟩
def cert_22727 : Cert := ⟨22727, 5, [(2, 1, cert_2), (11, 1, cert_11), (1033, 1, cert_1033)]⟩
def cert_22739 : Cert := ⟨22739, 2, [(2, 1, cert_2), (11369, 1, cert_11369)]⟩
def cert_22741 : Cert := ⟨22741, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (379, 1, cert_379)]⟩
def cert_22751 : Cert := ⟨22751, 21, [(2, 1, cert_2), (5, 3, cert_5), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_22769 : Cert := ⟨22769, 3, [(2, 4, cert_2), (1423, 1, cert_1423)]⟩
def cert_22777 : Cert := ⟨22777, 7, [(2, 3, cert_2), (3, 1, cert_3), (13, 1, cert_13), (73, 1, cert_73)]⟩
def cert_22783 : Cert := ⟨22783, 3, [(2, 1, cert_2), (3, 1, cert_3), (3797, 1, cert_3797)]⟩
def cert_22787 : Cert := ⟨22787, 2, [(2, 1, cert_2), (11393, 1, cert_11393)]⟩
def cert_22807 : Cert := ⟨22807, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (181, 1, cert_181)]⟩
def cert_22811 : Cert := ⟨22811, 6, [(2, 1, cert_2), (5, 1, cert_5), (2281, 1, cert_2281)]⟩
def cert_22817 : Cert := ⟨22817, 3, [(2, 5, cert_2), (23, 1, cert_23), (31, 1, cert_31)]⟩
def cert_22853 : Cert := ⟨22853, 2, [(2, 2, cert_2), (29, 1, cert_29), (197, 1, cert_197)]⟩
def cert_22859 : Cert := ⟨22859, 2, [(2, 1, cert_2), (11, 1, cert_11), (1039, 1, cert_1039)]⟩
def cert_22861 : Cert := ⟨22861, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (127, 1, cert_127)]⟩
def cert_22871 : Cert := ⟨22871, 7, [(2, 1, cert_2), (5, 1, cert_5), (2287, 1, cert_2287)]⟩
def cert_22877 : Cert := ⟨22877, 2, [(2, 2, cert_2), (7, 1, cert_7), (19, 1, cert_19), (43, 1, cert_43)]⟩
def cert_22901 : Cert := ⟨22901, 2, [(2, 2, cert_2), (5, 2, cert_5), (229, 1, cert_229)]⟩
def cert_22907 : Cert := ⟨22907, 5, [(2, 1, cert_2), (13, 1, cert_13), (881, 1, cert_881)]⟩
def cert_22921 : Cert := ⟨22921, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (191, 1, cert_191)]⟩
def cert_22937 : Cert := ⟨22937, 3, [(2, 3, cert_2), (47, 1, cert_47), (61, 1, cert_61)]⟩
def cert_22943 : Cert := ⟨22943, 5, [(2, 1, cert_2), (11471, 1, cert_11471)]⟩
def cert_22961 : Cert := ⟨22961, 6, [(2, 4, cert_2), (5, 1, cert_5), (7, 1, cert_7), (41, 1, cert_41)]⟩
def cert_22963 : Cert := ⟨22963, 3, [(2, 1, cert_2), (3, 1, cert_3), (43, 1, cert_43), (89, 1, cert_89)]⟩
def cert_22973 : Cert := ⟨22973, 2, [(2, 2, cert_2), (5743, 1, cert_5743)]⟩
def cert_22993 : Cert := ⟨22993, 5, [(2, 4, cert_2), (3, 1, cert_3), (479, 1, cert_479)]⟩
def cert_23003 : Cert := ⟨23003, 2, [(2, 1, cert_2), (7, 1, cert_7), (31, 1, cert_31), (53, 1, cert_53)]⟩
def cert_23011 : Cert := ⟨23011, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (59, 1, cert_59)]⟩
def cert_23017 : Cert := ⟨23017, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (137, 1, cert_137)]⟩
def cert_23021 : Cert := ⟨23021, 2, [(2, 2, cert_2), (5, 1, cert_5), (1151, 1, cert_1151)]⟩
def cert_23027 : Cert := ⟨23027, 2, [(2, 1, cert_2), (29, 1, cert_29), (397, 1, cert_397)]⟩
def cert_23029 : Cert := ⟨23029, 2, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (101, 1, cert_101)]⟩
def cert_23039 : Cert := ⟨23039, 7, [(2, 1, cert_2), (11519, 1, cert_11519)]⟩
def cert_23041 : Cert := ⟨23041, 11, [(2, 9, cert_2), (3, 2, cert_3), (5, 1, cert_5)]⟩
def cert_23053 : Cert := ⟨23053, 2, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (113, 1, cert_113)]⟩
def cert_23057 : Cert := ⟨23057, 5, [(2, 4, cert_2), (11, 1, cert_11), (131, 1, cert_131)]⟩
def cert_23059 : Cert := ⟨23059, 3, [(2, 1, cert_2), (3, 3, cert_3), (7, 1, cert_7), (61, 1, cert_61)]⟩
def cert_23063 : Cert := ⟨23063, 5, [(2, 1, cert_2), (13, 1, cert_13), (887, 1, cert_887)]⟩
def cert_23071 : Cert := ⟨23071, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (769, 1, cert_769)]⟩
def cert_23081 : Cert := ⟨23081, 3, [(2, 3, cert_2), (5, 1, cert_5), (577, 1, cert_577)]⟩
def cert_23087 : Cert := ⟨23087, 5, [(2, 1, cert_2), (7, 1, cert_7), (17, 1, cert_17), (97, 1, cert_97)]⟩
def cert_23099 : Cert := ⟨23099, 2, [(2, 1, cert_2), (11549, 1, cert_11549)]⟩
def cert_23117 : Cert := ⟨23117, 2, [(2, 2, cert_2), (5779, 1, cert_5779)]⟩
def cert_23131 : Cert := ⟨23131, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (257, 1, cert_257)]⟩
def cert_23143 : Cert := ⟨23143, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_23159 : Cert := ⟨23159, 11, [(2, 1, cert_2), (11579, 1, cert_11579)]⟩
def cert_23167 : Cert := ⟨23167, 3, [(2, 1, cert_2), (3, 4, cert_3), (11, 1, cert_11), (13, 1, cert_13)]⟩
def cert_23173 : Cert := ⟨23173, 5, [(2, 2, cert_2), (3, 1, cert_3), (1931, 1, cert_1931)]⟩
def cert_23189 : Cert := ⟨23189, 2, [(2, 2, cert_2), (11, 1, cert_11), (17, 1, cert_17), (31, 1, cert_31)]⟩
def cert_23197 : Cert := ⟨23197, 2, [(2, 2, cert_2), (3, 1, cert_3), (1933, 1, cert_1933)]⟩
def cert_23201 : Cert := ⟨23201, 3, [(2, 5, cert_2), (5, 2, cert_5), (29, 1, cert_29)]⟩
def cert_23203 : Cert := ⟨23203, 3, [(2, 1, cert_2), (3, 2, cert_3), (1289, 1, cert_1289)]⟩
def cert_23209 : Cert := ⟨23209, 31, [(2, 3, cert_2), (3, 1, cert_3), (967, 1, cert_967)]⟩
def cert_23227 : Cert := ⟨23227, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (79, 1, cert_79)]⟩
def cert_23251 : Cert := ⟨23251, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 3, cert_5), (31, 1, cert_31)]⟩
def cert_23269 : Cert := ⟨23269, 6, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (277, 1, cert_277)]⟩
def cert_23279 : Cert := ⟨23279, 7, [(2, 1, cert_2), (103, 1, cert_103), (113, 1, cert_113)]⟩
def cert_23291 : Cert := ⟨23291, 6, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (137, 1, cert_137)]⟩
def cert_23293 : Cert := ⟨23293, 5, [(2, 2, cert_2), (3, 2, cert_3), (647, 1, cert_647)]⟩
def cert_23297 : Cert := ⟨23297, 3, [(2, 8, cert_2), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_23311 : Cert := ⟨23311, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (37, 1, cert_37)]⟩
def cert_23321 : Cert := ⟨23321, 3, [(2, 3, cert_2), (5, 1, cert_5), (11, 1, cert_11), (53, 1, cert_53)]⟩
def cert_23327 : Cert := ⟨23327, 5, [(2, 1, cert_2), (107, 1, cert_107), (109, 1, cert_109)]⟩
def cert_23333 : Cert := ⟨23333, 2, [(2, 2, cert_2), (19, 1, cert_19), (307, 1, cert_307)]⟩
def cert_23339 : Cert := ⟨23339, 2, [(2, 1, cert_2), (7, 1, cert_7), (1667, 1, cert_1667)]⟩
def cert_23357 : Cert := ⟨23357, 2, [(2, 2, cert_2), (5839, 1, cert_5839)]⟩
def cert_23369 : Cert := ⟨23369, 3, [(2, 3, cert_2), (23, 1, cert_23), (127, 1, cert_127)]⟩
def cert_23399 : Cert := ⟨23399, 17, [(2, 1, cert_2), (11699, 1, cert_11699)]⟩
def cert_23417 : Cert := ⟨23417, 3, [(2, 3, cert_2), (2927, 1, cert_2927)]⟩
def cert_23431 : Cert := ⟨23431, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (71, 1, cert_71)]⟩
def cert_23447 : Cert := ⟨23447, 5, [(2, 1, cert_2), (19, 1, cert_19), (617, 1, cert_617)]⟩
def cert_23459 : Cert := ⟨23459, 2, [(2, 1, cert_2), (37, 1, cert_37), (317, 1, cert_317)]⟩
def cert_23473 : Cert := ⟨23473, 5, [(2, 4, cert_2), (3, 2, cert_3), (163, 1, cert_163)]⟩
def cert_23497 : Cert := ⟨23497, 5, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (89, 1, cert_89)]⟩
def cert_23509 : Cert := ⟨23509, 2, [(2, 2, cert_2), (3, 2, cert_3), (653, 1, cert_653)]⟩
def cert_23531 : Cert := ⟨23531, 2, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (181, 1, cert_181)]⟩
def cert_23537 : Cert := ⟨23537, 3, [(2, 4, cert_2), (1471, 1, cert_1471)]⟩
def cert_23539 : Cert := ⟨23539, 2, [(2, 1, cert_2), (3, 1, cert_3), (3923, 1, cert_3923)]⟩
def cert_23549 : Cert := ⟨23549, 2, [(2, 2, cert_2), (7, 1, cert_7), (29, 2, cert_29)]⟩
def cert_23557 : Cert := ⟨23557, 5, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (151, 1, cert_151)]⟩
def cert_23561 : Cert := ⟨23561, 3, [(2, 3, cert_2), (5, 1, cert_5), (19, 1, cert_19), (31, 1, cert_31)]⟩
def cert_23563 : Cert := ⟨23563, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_23567 : Cert := ⟨23567, 5, [(2, 1, cert_2), (11783, 1, cert_11783)]⟩
def cert_23581 : Cert := ⟨23581, 6, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (131, 1, cert_131)]⟩
def cert_23593 : Cert := ⟨23593, 5, [(2, 3, cert_2), (3, 1, cert_3), (983, 1, cert_983)]⟩
def cert_23599 : Cert := ⟨23599, 3, [(2, 1, cert_2), (3, 3, cert_3), (19, 1, cert_19), (23, 1, cert_23)]⟩
def cert_23603 : Cert := ⟨23603, 2, [(2, 1, cert_2), (11801, 1, cert_11801)]⟩
def cert_23609 : Cert := ⟨23609, 6, [(2, 3, cert_2), (13, 1, cert_13), (227, 1, cert_227)]⟩
def cert_23623 : Cert := ⟨23623, 6, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (127, 1, cert_127)]⟩
def cert_23627 : Cert := ⟨23627, 2, [(2, 1, cert_2), (11813, 1, cert_11813)]⟩
def cert_23629 : Cert := ⟨23629, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (179, 1, cert_179)]⟩
def cert_23633 : Cert := ⟨23633, 5, [(2, 4, cert_2), (7, 1, cert_7), (211, 1, cert_211)]⟩
def cert_23663 : Cert := ⟨23663, 5, [(2, 1, cert_2), (11831, 1, cert_11831)]⟩
def cert_23669 : Cert := ⟨23669, 2, [(2, 2, cert_2), (61, 1, cert_61), (97, 1, cert_97)]⟩
def cert_23671 : Cert := ⟨23671, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (263, 1, cert_263)]⟩
def cert_23677 : Cert := ⟨23677, 5, [(2, 2, cert_2), (3, 1, cert_3), (1973, 1, cert_1973)]⟩
def cert_23687 : Cert := ⟨23687, 5, [(2, 1, cert_2), (13, 1, cert_13), (911, 1, cert_911)]⟩
def cert_23689 : Cert := ⟨23689, 11, [(2, 3, cert_2), (3, 2, cert_3), (7, 1, cert_7), (47, 1, cert_47)]⟩
def cert_23719 : Cert := ⟨23719, 6, [(2, 1, cert_2), (3, 1, cert_3), (59, 1, cert_59), (67, 1, cert_67)]⟩
def cert_23741 : Cert := ⟨23741, 2, [(2, 2, cert_2), (5, 1, cert_5), (1187, 1, cert_1187)]⟩
def cert_23743 : Cert := ⟨23743, 3, [(2, 1, cert_2), (3, 2, cert_3), (1319, 1, cert_1319)]⟩
def cert_23747 : Cert := ⟨23747, 2, [(2, 1, cert_2), (31, 1, cert_31), (383, 1, cert_383)]⟩
def cert_23753 : Cert := ⟨23753, 3, [(2, 3, cert_2), (2969, 1, cert_2969)]⟩
def cert_23761 : Cert := ⟨23761, 7, [(2, 4, cert_2), (3, 3, cert_3), (5, 1, cert_5), (11, 1, cert_11)]⟩
def cert_23767 : Cert := ⟨23767, 3, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (233, 1, cert_233)]⟩
def cert_23773 : Cert := ⟨23773, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (283, 1, cert_283)]⟩
def cert_23789 : Cert := ⟨23789, 2, [(2, 2, cert_2), (19, 1, cert_19), (313, 1, cert_313)]⟩
def cert_23801 : Cert := ⟨23801, 3, [(2, 3, cert_2), (5, 2, cert_5), (7, 1, cert_7), (17, 1, cert_17)]⟩
def cert_23813 : Cert := ⟨23813, 2, [(2, 2, cert_2), (5953, 1, cert_5953)]⟩
def cert_23819 : Cert := ⟨23819, 2, [(2, 1, cert_2), (11909, 1, cert_11909)]⟩
def cert_23827 : Cert := ⟨23827, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (19, 2, cert_19)]⟩
def cert_23831 : Cert := ⟨23831, 11, [(2, 1, cert_2), (5, 1, cert_5), (2383, 1, cert_2383)]⟩
def cert_23833 : Cert := ⟨23833, 5, [(2, 3, cert_2), (3, 2, cert_3), (331, 1, cert_331)]⟩
def cert_23857 : Cert := ⟨23857, 5, [(2, 4, cert_2), (3, 1, cert_3), (7, 1, cert_7), (71, 1, cert_71)]⟩
def cert_23869 : Cert := ⟨23869, 2, [(2, 2, cert_2), (3, 3, cert_3), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_23873 : Cert := ⟨23873, 3, [(2, 6, cert_2), (373, 1, cert_373)]⟩
def cert_23887 : Cert := ⟨23887, 3, [(2, 1, cert_2), (3, 2, cert_3), (1327, 1, cert_1327)]⟩
def cert_23893 : Cert := ⟨23893, 5, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (181, 1, cert_181)]⟩
def cert_23899 : Cert := ⟨23899, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (569, 1, cert_569)]⟩
def cert_23909 : Cert := ⟨23909, 2, [(2, 2, cert_2), (43, 1, cert_43), (139, 1, cert_139)]⟩
def cert_23911 : Cert := ⟨23911, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (797, 1, cert_797)]⟩
def cert_23917 : Cert := ⟨23917, 2, [(2, 2, cert_2), (3, 1, cert_3), (1993, 1, cert_1993)]⟩
def cert_23929 : Cert := ⟨23929, 7, [(2, 3, cert_2), (3, 1, cert_3), (997, 1, cert_997)]⟩
def cert_23957 : Cert := ⟨23957, 2, [(2, 2, cert_2), (53, 1, cert_53), (113, 1, cert_113)]⟩
def cert_23971 : Cert := ⟨23971, 10, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (47, 1, cert_47)]⟩
def cert_23977 : Cert := ⟨23977, 5, [(2, 3, cert_2), (3, 4, cert_3), (37, 1, cert_37)]⟩
def cert_23981 : Cert := ⟨23981, 3, [(2, 2, cert_2), (5, 1, cert_5), (11, 1, cert_11), (109, 1, cert_109)]⟩
def cert_23993 : Cert := ⟨23993, 3, [(2, 3, cert_2), (2999, 1, cert_2999)]⟩
def cert_24001 : Cert := ⟨24001, 14, [(2, 6, cert_2), (3, 1, cert_3), (5, 3, cert_5)]⟩
def cert_24007 : Cert := ⟨24007, 17, [(2, 1, cert_2), (3, 1, cert_3), (4001, 1, cert_4001)]⟩
def cert_24019 : Cert := ⟨24019, 2, [(2, 1, cert_2), (3, 1, cert_3), (4003, 1, cert_4003)]⟩
def cert_24023 : Cert := ⟨24023, 5, [(2, 1, cert_2), (12011, 1, cert_12011)]⟩
def cert_24029 : Cert := ⟨24029, 2, [(2, 2, cert_2), (6007, 1, cert_6007)]⟩
def cert_24043 : Cert := ⟨24043, 2, [(2, 1, cert_2), (3, 1, cert_3), (4007, 1, cert_4007)]⟩
def cert_24049 : Cert := ⟨24049, 19, [(2, 4, cert_2), (3, 2, cert_3), (167, 1, cert_167)]⟩
def cert_24061 : Cert := ⟨24061, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (401, 1, cert_401)]⟩
def cert_24071 : Cert := ⟨24071, 11, [(2, 1, cert_2), (5, 1, cert_5), (29, 1, cert_29), (83, 1, cert_83)]⟩
def cert_24077 : Cert := ⟨24077, 2, [(2, 2, cert_2), (13, 1, cert_13), (463, 1, cert_463)]⟩
def cert_24083 : Cert := ⟨24083, 2, [(2, 1, cert_2), (12041, 1, cert_12041)]⟩
def cert_24091 : Cert := ⟨24091, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (73, 1, cert_73)]⟩
def cert_24097 : Cert := ⟨24097, 5, [(2, 5, cert_2), (3, 1, cert_3), (251, 1, cert_251)]⟩
def cert_24103 : Cert := ⟨24103, 5, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (103, 1, cert_103)]⟩
def cert_24109 : Cert := ⟨24109, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 2, cert_7), (41, 1, cert_41)]⟩
def cert_24113 : Cert := ⟨24113, 3, [(2, 4, cert_2), (11, 1, cert_11), (137, 1, cert_137)]⟩
def cert_24121 : Cert := ⟨24121, 13, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (67, 1, cert_67)]⟩
def cert_24133 : Cert := ⟨24133, 6, [(2, 2, cert_2), (3, 1, cert_3), (2011, 1, cert_2011)]⟩
def cert_24137 : Cert := ⟨24137, 3, [(2, 3, cert_2), (7, 1, cert_7), (431, 1, cert_431)]⟩
def cert_24151 : Cert := ⟨24151, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (7, 1, cert_7), (23, 1, cert_23)]⟩
def cert_24169 : Cert := ⟨24169, 11, [(2, 3, cert_2), (3, 1, cert_3), (19, 1, cert_19), (53, 1, cert_53)]⟩
def cert_24179 : Cert := ⟨24179, 2, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (157, 1, cert_157)]⟩
def cert_24181 : Cert := ⟨24181, 17, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (31, 1, cert_31)]⟩
def cert_24197 : Cert := ⟨24197, 2, [(2, 2, cert_2), (23, 1, cert_23), (263, 1, cert_263)]⟩
def cert_24203 : Cert := ⟨24203, 2, [(2, 1, cert_2), (12101, 1, cert_12101)]⟩
def cert_24223 : Cert := ⟨24223, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (367, 1, cert_367)]⟩
def cert_24229 : Cert := ⟨24229, 2, [(2, 2, cert_2), (3, 2, cert_3), (673, 1, cert_673)]⟩
def cert_24239 : Cert := ⟨24239, 13, [(2, 1, cert_2), (12119, 1, cert_12119)]⟩
def cert_24247 : Cert := ⟨24247, 3, [(2, 1, cert_2), (3, 3, cert_3), (449, 1, cert_449)]⟩
def cert_24251 : Cert := ⟨24251, 6, [(2, 1, cert_2), (5, 3, cert_5), (97, 1, cert_97)]⟩
def cert_24281 : Cert := ⟨24281, 3, [(2, 3, cert_2), (5, 1, cert_5), (607, 1, cert_607)]⟩
def cert_24317 : Cert := ⟨24317, 2, [(2, 2, cert_2), (6079, 1, cert_6079)]⟩
def cert_24329 : Cert := ⟨24329, 3, [(2, 3, cert_2), (3041, 1, cert_3041)]⟩
def cert_24337 : Cert := ⟨24337, 5, [(2, 4, cert_2), (3, 2, cert_3), (13, 2, cert_13)]⟩
def cert_24359 : Cert := ⟨24359, 11, [(2, 1, cert_2), (19, 1, cert_19), (641, 1, cert_641)]⟩
def cert_24371 : Cert := ⟨24371, 2, [(2, 1, cert_2), (5, 1, cert_5), (2437, 1, cert_2437)]⟩
def cert_24373 : Cert := ⟨24373, 7, [(2, 2, cert_2), (3, 2, cert_3), (677, 1, cert_677)]⟩
def cert_24379 : Cert := ⟨24379, 2, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (239, 1, cert_239)]⟩
def cert_24391 : Cert := ⟨24391, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (271, 1, cert_271)]⟩
def cert_24407 : Cert := ⟨24407, 5, [(2, 1, cert_2), (12203, 1, cert_12203)]⟩
def cert_24413 : Cert := ⟨24413, 2, [(2, 2, cert_2), (17, 1, cert_17), (359, 1, cert_359)]⟩
def cert_24419 : Cert := ⟨24419, 2, [(2, 1, cert_2), (29, 1, cert_29), (421, 1, cert_421)]⟩
def cert_24421 : Cert := ⟨24421, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (37, 1, cert_37)]⟩
def cert_24439 : Cert := ⟨24439, 6, [(2, 1, cert_2), (3, 1, cert_3), (4073, 1, cert_4073)]⟩
def cert_24443 : Cert := ⟨24443, 2, [(2, 1, cert_2), (11, 2, cert_11), (101, 1, cert_101)]⟩
def cert_24469 : Cert := ⟨24469, 14, [(2, 2, cert_2), (3, 1, cert_3), (2039, 1, cert_2039)]⟩
def cert_24473 : Cert := ⟨24473, 3, [(2, 3, cert_2), (7, 1, cert_7), (19, 1, cert_19), (23, 1, cert_23)]⟩
def cert_24481 : Cert := ⟨24481, 11, [(2, 5, cert_2), (3, 2, cert_3), (5, 1, cert_5), (17, 1, cert_17)]⟩
def cert_24499 : Cert := ⟨24499, 2, [(2, 1, cert_2), (3, 2, cert_3), (1361, 1, cert_1361)]⟩
def cert_24509 : Cert := ⟨24509, 2, [(2, 2, cert_2), (11, 1, cert_11), (557, 1, cert_557)]⟩
def cert_24517 : Cert := ⟨24517, 5, [(2, 2, cert_2), (3, 3, cert_3), (227, 1, cert_227)]⟩
def cert_24527 : Cert := ⟨24527, 5, [(2, 1, cert_2), (12263, 1, cert_12263)]⟩
def cert_24533 : Cert := ⟨24533, 2, [(2, 2, cert_2), (6133, 1, cert_6133)]⟩
def cert_24547 : Cert := ⟨24547, 2, [(2, 1, cert_2), (3, 1, cert_3), (4091, 1, cert_4091)]⟩
def cert_24551 : Cert := ⟨24551, 7, [(2, 1, cert_2), (5, 2, cert_5), (491, 1, cert_491)]⟩
def cert_24571 : Cert := ⟨24571, 7, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_24611 : Cert := ⟨24611, 13, [(2, 1, cert_2), (5, 1, cert_5), (23, 1, cert_23), (107, 1, cert_107)]⟩
def cert_24623 : Cert := ⟨24623, 5, [(2, 1, cert_2), (13, 1, cert_13), (947, 1, cert_947)]⟩
def cert_24631 : Cert := ⟨24631, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (821, 1, cert_821)]⟩
def cert_24659 : Cert := ⟨24659, 2, [(2, 1, cert_2), (12329, 1, cert_12329)]⟩
def cert_24671 : Cert := ⟨24671, 11, [(2, 1, cert_2), (5, 1, cert_5), (2467, 1, cert_2467)]⟩
def cert_24677 : Cert := ⟨24677, 2, [(2, 2, cert_2), (31, 1, cert_31), (199, 1, cert_199)]⟩
def cert_24683 : Cert := ⟨24683, 2, [(2, 1, cert_2), (7, 1, cert_7), (41, 1, cert_41), (43, 1, cert_43)]⟩
def cert_24691 : Cert := ⟨24691, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (823, 1, cert_823)]⟩
def cert_24697 : Cert := ⟨24697, 5, [(2, 3, cert_2), (3, 2, cert_3), (7, 3, cert_7)]⟩
def cert_24709 : Cert := ⟨24709, 2, [(2, 2, cert_2), (3, 1, cert_3), (29, 1, cert_29), (71, 1, cert_71)]⟩
def cert_24733 : Cert := ⟨24733, 2, [(2, 2, cert_2), (3, 3, cert_3), (229, 1, cert_229)]⟩
def cert_24749 : Cert := ⟨24749, 2, [(2, 2, cert_2), (23, 1, cert_23), (269, 1, cert_269)]⟩
def cert_24763 : Cert := ⟨24763, 2, [(2, 1, cert_2), (3, 1, cert_3), (4127, 1, cert_4127)]⟩
def cert_24767 : Cert := ⟨24767, 5, [(2, 1, cert_2), (7, 1, cert_7), (29, 1, cert_29), (61, 1, cert_61)]⟩
def cert_24781 : Cert := ⟨24781, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (59, 1, cert_59)]⟩
def cert_24793 : Cert := ⟨24793, 5, [(2, 3, cert_2), (3, 1, cert_3), (1033, 1, cert_1033)]⟩
def cert_24799 : Cert := ⟨24799, 6, [(2, 1, cert_2), (3, 1, cert_3), (4133, 1, cert_4133)]⟩
def cert_24809 : Cert := ⟨24809, 6, [(2, 3, cert_2), (7, 1, cert_7), (443, 1, cert_443)]⟩
def cert_24821 : Cert := ⟨24821, 2, [(2, 2, cert_2), (5, 1, cert_5), (17, 1, cert_17), (73, 1, cert_73)]⟩
def cert_24841 : Cert := ⟨24841, 14, [(2, 3, cert_2), (3, 3, cert_3), (5, 1, cert_5), (23, 1, cert_23)]⟩
def cert_24847 : Cert := ⟨24847, 3, [(2, 1, cert_2), (3, 1, cert_3), (41, 1, cert_41), (101, 1, cert_101)]⟩
def cert_24851 : Cert := ⟨24851, 2, [(2, 1, cert_2), (5, 2, cert_5), (7, 1, cert_7), (71, 1, cert_71)]⟩
def cert_24859 : Cert := ⟨24859, 2, [(2, 1, cert_2), (3, 2, cert_3), (1381, 1, cert_1381)]⟩
def cert_24877 : Cert := ⟨24877, 5, [(2, 2, cert_2), (3, 2, cert_3), (691, 1, cert_691)]⟩
def cert_24889 : Cert := ⟨24889, 11, [(2, 3, cert_2), (3, 1, cert_3), (17, 1, cert_17), (61, 1, cert_61)]⟩
def cert_24907 : Cert := ⟨24907, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (593, 1, cert_593)]⟩
def cert_24917 : Cert := ⟨24917, 2, [(2, 2, cert_2), (6229, 1, cert_6229)]⟩
def cert_24919 : Cert := ⟨24919, 3, [(2, 1, cert_2), (3, 1, cert_3), (4153, 1, cert_4153)]⟩
def cert_24923 : Cert := ⟨24923, 2, [(2, 1, cert_2), (17, 1, cert_17), (733, 1, cert_733)]⟩
def cert_24943 : Cert := ⟨24943, 5, [(2, 1, cert_2), (3, 1, cert_3), (4157, 1, cert_4157)]⟩
def cert_24953 : Cert := ⟨24953, 3, [(2, 3, cert_2), (3119, 1, cert_3119)]⟩
def cert_24967 : Cert := ⟨24967, 3, [(2, 1, cert_2), (3, 2, cert_3), (19, 1, cert_19), (73, 1, cert_73)]⟩
def cert_24971 : Cert := ⟨24971, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (227, 1, cert_227)]⟩
def cert_24977 : Cert := ⟨24977, 3, [(2, 4, cert_2), (7, 1, cert_7), (223, 1, cert_223)]⟩
def cert_24989 : Cert := ⟨24989, 2, [(2, 2, cert_2), (6247, 1, cert_6247)]⟩
def cert_25013 : Cert := ⟨25013, 2, [(2, 2, cert_2), (13, 2, cert_13), (37, 1, cert_37)]⟩
def cert_25031 : Cert := ⟨25031, 13, [(2, 1, cert_2), (5, 1, cert_5), (2503, 1, cert_2503)]⟩
def cert_25033 : Cert := ⟨25033, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (149, 1, cert_149)]⟩
def cert_25037 : Cert := ⟨25037, 2, [(2, 2, cert_2), (11, 1, cert_11), (569, 1, cert_569)]⟩
def cert_25057 : Cert := ⟨25057, 5, [(2, 5, cert_2), (3, 3, cert_3), (29, 1, cert_29)]⟩
def cert_25073 : Cert := ⟨25073, 3, [(2, 4, cert_2), (1567, 1, cert_1567)]⟩
def cert_25087 : Cert := ⟨25087, 3, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (113, 1, cert_113)]⟩
def cert_25097 : Cert := ⟨25097, 3, [(2, 3, cert_2), (3137, 1, cert_3137)]⟩
def cert_25111 : Cert := ⟨25111, 3, [(2, 1, cert_2), (3, 4, cert_3), (5, 1, cert_5), (31, 1, cert_31)]⟩
def cert_25117 : Cert := ⟨25117, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (23, 1, cert_23)]⟩
def cert_25121 : Cert := ⟨25121, 3, [(2, 5, cert_2), (5, 1, cert_5), (157, 1, cert_157)]⟩
def cert_25127 : Cert := ⟨25127, 5, [(2, 1, cert_2), (17, 1, cert_17), (739, 1, cert_739)]⟩
def cert_25147 : Cert := ⟨25147, 2, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (127, 1, cert_127)]⟩
def cert_25153 : Cert := ⟨25153, 10, [(2, 6, cert_2), (3, 1, cert_3), (131, 1, cert_131)]⟩
def cert_25163 : Cert := ⟨25163, 2, [(2, 1, cert_2), (23, 1, cert_23), (547, 1, cert_547)]⟩
def cert_25169 : Cert := ⟨25169, 3, [(2, 4, cert_2), (11, 2, cert_11), (13, 1, cert_13)]⟩
def cert_25171 : Cert := ⟨25171, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (839, 1, cert_839)]⟩
def cert_25183 : Cert := ⟨25183, 5, [(2, 1, cert_2), (3, 2, cert_3), (1399, 1, cert_1399)]⟩
def cert_25189 : Cert := ⟨25189, 2, [(2, 2, cert_2), (3, 1, cert_3), (2099, 1, cert_2099)]⟩
def cert_25219 : Cert := ⟨25219, 2, [(2, 1, cert_2), (3, 3, cert_3), (467, 1, cert_467)]⟩
def cert_25229 : Cert := ⟨25229, 2, [(2, 2, cert_2), (7, 1, cert_7), (17, 1, cert_17), (53, 1, cert_53)]⟩
def cert_25237 : Cert := ⟨25237, 2, [(2, 2, cert_2), (3, 2, cert_3), (701, 1, cert_701)]⟩
def cert_25243 : Cert := ⟨25243, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (601, 1, cert_601)]⟩
def cert_25247 : Cert := ⟨25247, 5, [(2, 1, cert_2), (13, 1, cert_13), (971, 1, cert_971)]⟩
def cert_25253 : Cert := ⟨25253, 2, [(2, 2, cert_2), (59, 1, cert_59), (107, 1, cert_107)]⟩
def cert_25261 : Cert := ⟨25261, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (421, 1, cert_421)]⟩
def cert_25301 : Cert := ⟨25301, 3, [(2, 2, cert_2), (5, 2, cert_5), (11, 1, cert_11), (23, 1, cert_23)]⟩
def cert_25303 : Cert := ⟨25303, 3, [(2, 1, cert_2), (3, 1, cert_3), (4217, 1, cert_4217)]⟩
def cert_25307 : Cert := ⟨25307, 2, [(2, 1, cert_2), (12653, 1, cert_12653)]⟩
def cert_25309 : Cert := ⟨25309, 13, [(2, 2, cert_2), (3, 2, cert_3), (19, 1, cert_19), (37, 1, cert_37)]⟩
def cert_25321 : Cert := ⟨25321, 19, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (211, 1, cert_211)]⟩
def cert_25343 : Cert := ⟨25343, 5, [(2, 1, cert_2), (12671, 1, cert_12671)]⟩
def cert_25349 : Cert := ⟨25349, 2, [(2, 2, cert_2), (6337, 1, cert_6337)]⟩
def cert_25357 : Cert := ⟨25357, 2, [(2, 2, cert_2), (3, 1, cert_3), (2113, 1, cert_2113)]⟩
def cert_25367 : Cert := ⟨25367, 5, [(2, 1, cert_2), (11, 1, cert_11), (1153, 1, cert_1153)]⟩
def cert_25373 : Cert := ⟨25373, 2, [(2, 2, cert_2), (6343, 1, cert_6343)]⟩
def cert_25391 : Cert := ⟨25391, 7, [(2, 1, cert_2), (5, 1, cert_5), (2539, 1, cert_2539)]⟩
def cert_25409 : Cert := ⟨25409, 3, [(2, 6, cert_2), (397, 1, cert_397)]⟩
def cert_25411 : Cert := ⟨25411, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (11, 2, cert_11)]⟩
def cert_25423 : Cert := ⟨25423, 3, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (223, 1, cert_223)]⟩
def cert_25439 : Cert := ⟨25439, 7, [(2, 1, cert_2), (7, 1, cert_7), (23, 1, cert_23), (79, 1, cert_79)]⟩
def cert_25447 : Cert := ⟨25447, 3, [(2, 1, cert_2), (3, 1, cert_3), (4241, 1, cert_4241)]⟩
def cert_25453 : Cert := ⟨25453, 2, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (101, 1, cert_101)]⟩
def cert_25457 : Cert := ⟨25457, 3, [(2, 4, cert_2), (37, 1, cert_37), (43, 1, cert_43)]⟩
def cert_25463 : Cert := ⟨25463, 5, [(2, 1, cert_2), (29, 1, cert_29), (439, 1, cert_439)]⟩
def cert_25469 : Cert := ⟨25469, 2, [(2, 2, cert_2), (6367, 1, cert_6367)]⟩
def cert_25471 : Cert := ⟨25471, 6, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (283, 1, cert_283)]⟩
def cert_25523 : Cert := ⟨25523, 2, [(2, 1, cert_2), (7, 1, cert_7), (1823, 1, cert_1823)]⟩
def cert_25537 : Cert := ⟨25537, 10, [(2, 6, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 1, cert_19)]⟩
def cert_25541 : Cert := ⟨25541, 2, [(2, 2, cert_2), (5, 1, cert_5), (1277, 1, cert_1277)]⟩
def cert_25561 : Cert := ⟨25561, 11, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (71, 1, cert_71)]⟩
def cert_25577 : Cert := ⟨25577, 3, [(2, 3, cert_2), (23, 1, cert_23), (139, 1, cert_139)]⟩
def cert_25579 : Cert := ⟨25579, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 2, cert_7), (29, 1, cert_29)]⟩
def cert_25583 : Cert := ⟨25583, 5, [(2, 1, cert_2), (12791, 1, cert_12791)]⟩
def cert_25589 : Cert := ⟨25589, 2, [(2, 2, cert_2), (6397, 1, cert_6397)]⟩
def cert_25601 : Cert := ⟨25601, 3, [(2, 10, cert_2), (5, 2, cert_5)]⟩
def cert_25603 : Cert := ⟨25603, 2, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (251, 1, cert_251)]⟩
def cert_25609 : Cert := ⟨25609, 7, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (97, 1, cert_97)]⟩
def cert_25621 : Cert := ⟨25621, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (61, 1, cert_61)]⟩
def cert_25633 : Cert := ⟨25633, 5, [(2, 5, cert_2), (3, 2, cert_3), (89, 1, cert_89)]⟩
def cert_25639 : Cert := ⟨25639, 3, [(2, 1, cert_2), (3, 1, cert_3), (4273, 1, cert_4273)]⟩
def cert_25643 : Cert := ⟨25643, 2, [(2, 1, cert_2), (12821, 1, cert_12821)]⟩
def cert_25657 : Cert := ⟨25657, 5, [(2, 3, cert_2), (3, 1, cert_3), (1069, 1, cert_1069)]⟩
def cert_25673 : Cert := ⟨25673, 3, [(2, 3, cert_2), (3209, 1, cert_3209)]⟩
def cert_25679 : Cert := ⟨25679, 11, [(2, 1, cert_2), (37, 1, cert_37), (347, 1, cert_347)]⟩
def cert_25693 : Cert := ⟨25693, 2, [(2, 2, cert_2), (3, 1, cert_3), (2141, 1, cert_2141)]⟩
def cert_25703 : Cert := ⟨25703, 5, [(2, 1, cert_2), (71, 1, cert_71), (181, 1, cert_181)]⟩
def cert_25717 : Cert := ⟨25717, 2, [(2, 2, cert_2), (3, 1, cert_3), (2143, 1, cert_2143)]⟩
def cert_25733 : Cert := ⟨25733, 2, [(2, 2, cert_2), (7, 1, cert_7), (919, 1, cert_919)]⟩
def cert_25741 : Cert := ⟨25741, 6, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (11, 1, cert_11), (13, 1, cert_13)]⟩
def cert_25747 : Cert := ⟨25747, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (613, 1, cert_613)]⟩
def cert_25759 : Cert := ⟨25759, 3, [(2, 1, cert_2), (3, 5, cert_3), (53, 1, cert_53)]⟩
def cert_25763 : Cert := ⟨25763, 5, [(2, 1, cert_2), (11, 1, cert_11), (1171, 1, cert_1171)]⟩
def cert_25771 : Cert := ⟨25771, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (859, 1, cert_859)]⟩
def cert_25793 : Cert := ⟨25793, 3, [(2, 6, cert_2), (13, 1, cert_13), (31, 1, cert_31)]⟩
def cert_25799 : Cert := ⟨25799, 7, [(2, 1, cert_2), (12899, 1, cert_12899)]⟩
def cert_25801 : Cert := ⟨25801, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 2, cert_5), (43, 1, cert_43)]⟩
def cert_25819 : Cert := ⟨25819, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (331, 1, cert_331)]⟩
def cert_25841 : Cert := ⟨25841, 3, [(2, 4, cert_2), (5, 1, cert_5), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_25847 : Cert := ⟨25847, 5, [(2, 1, cert_2), (12923, 1, cert_12923)]⟩
def cert_25849 : Cert := ⟨25849, 7, [(2, 3, cert_2), (3, 2, cert_3), (359, 1, cert_359)]⟩
def cert_25867 : Cert := ⟨25867, 2, [(2, 1, cert_2), (3, 3, cert_3), (479, 1, cert_479)]⟩
def cert_25873 : Cert := ⟨25873, 10, [(2, 4, cert_2), (3, 1, cert_3), (7, 2, cert_7), (11, 1, cert_11)]⟩
def cert_25889 : Cert := ⟨25889, 3, [(2, 5, cert_2), (809, 1, cert_809)]⟩
def cert_25903 : Cert := ⟨25903, 5, [(2, 1, cert_2), (3, 2, cert_3), (1439, 1, cert_1439)]⟩
def cert_25913 : Cert := ⟨25913, 3, [(2, 3, cert_2), (41, 1, cert_41), (79, 1, cert_79)]⟩
def cert_25919 : Cert := ⟨25919, 11, [(2, 1, cert_2), (12959, 1, cert_12959)]⟩
def cert_25931 : Cert := ⟨25931, 2, [(2, 1, cert_2), (5, 1, cert_5), (2593, 1, cert_2593)]⟩
def cert_25933 : Cert := ⟨25933, 2, [(2, 2, cert_2), (3, 1, cert_3), (2161, 1, cert_2161)]⟩
def cert_25939 : Cert := ⟨25939, 3, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (131, 1, cert_131)]⟩
def cert_25943 : Cert := ⟨25943, 5, [(2, 1, cert_2), (7, 1, cert_7), (17, 1, cert_17), (109, 1, cert_109)]⟩
def cert_25951 : Cert := ⟨25951, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (173, 1, cert_173)]⟩
def cert_25981 : Cert := ⟨25981, 11, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (433, 1, cert_433)]⟩
def cert_25999 : Cert := ⟨25999, 7, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (619, 1, cert_619)]⟩
def cert_26003 : Cert := ⟨26003, 2, [(2, 1, cert_2), (13001, 1, cert_13001)]⟩
def cert_26017 : Cert := ⟨26017, 5, [(2, 5, cert_2), (3, 1, cert_3), (271, 1, cert_271)]⟩
def cert_26021 : Cert := ⟨26021, 2, [(2, 2, cert_2), (5, 1, cert_5), (1301, 1, cert_1301)]⟩
def cert_26029 : Cert := ⟨26029, 6, [(2, 2, cert_2), (3, 3, cert_3), (241, 1, cert_241)]⟩
def cert_26041 : Cert := ⟨26041, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (31, 1, cert_31)]⟩
def cert_26053 : Cert := ⟨26053, 2, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (167, 1, cert_167)]⟩
def cert_26083 : Cert := ⟨26083, 7, [(2, 1, cert_2), (3, 4, cert_3), (7, 1, cert_7), (23, 1, cert_23)]⟩
def cert_26099 : Cert := ⟨26099, 2, [(2, 1, cert_2), (13049, 1, cert_13049)]⟩
def cert_26107 : Cert := ⟨26107, 2, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (229, 1, cert_229)]⟩
def cert_26111 : Cert := ⟨26111, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (373, 1, cert_373)]⟩
def cert_26113 : Cert := ⟨26113, 7, [(2, 9, cert_2), (3, 1, cert_3), (17, 1, cert_17)]⟩
def cert_26119 : Cert := ⟨26119, 3, [(2, 1, cert_2), (3, 2, cert_3), (1451, 1, cert_1451)]⟩
def cert_26141 : Cert := ⟨26141, 2, [(2, 2, cert_2), (5, 1, cert_5), (1307, 1, cert_1307)]⟩
def cert_26153 : Cert := ⟨26153, 3, [(2, 3, cert_2), (7, 1, cert_7), (467, 1, cert_467)]⟩
def cert_26161 : Cert := ⟨26161, 13, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (109, 1, cert_109)]⟩
def cert_26171 : Cert := ⟨26171, 2, [(2, 1, cert_2), (5, 1, cert_5), (2617, 1, cert_2617)]⟩
def cert_26177 : Cert := ⟨26177, 3, [(2, 6, cert_2), (409, 1, cert_409)]⟩
def cert_26183 : Cert := ⟨26183, 5, [(2, 1, cert_2), (13, 1, cert_13), (19, 1, cert_19), (53, 1, cert_53)]⟩
def cert_26189 : Cert := ⟨26189, 2, [(2, 2, cert_2), (6547, 1, cert_6547)]⟩
def cert_26203 : Cert := ⟨26203, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (397, 1, cert_397)]⟩
def cert_26209 : Cert := ⟨26209, 11, [(2, 5, cert_2), (3, 2, cert_3), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_26227 : Cert := ⟨26227, 3, [(2, 1, cert_2), (3, 2, cert_3), (31, 1, cert_31), (47, 1, cert_47)]⟩
def cert_26237 : Cert := ⟨26237, 2, [(2, 2, cert_2), (7, 1, cert_7), (937, 1, cert_937)]⟩
def cert_26249 : Cert := ⟨26249, 3, [(2, 3, cert_2), (17, 1, cert_17), (193, 1, cert_193)]⟩
def cert_26251 : Cert := ⟨26251, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 4, cert_5), (7, 1, cert_7)]⟩
def cert_26261 : Cert := ⟨26261, 2, [(2, 2, cert_2), (5, 1, cert_5), (13, 1, cert_13), (101, 1, cert_101)]⟩
def cert_26263 : Cert := ⟨26263, 3, [(2, 1, cert_2), (3, 2, cert_3), (1459, 1, cert_1459)]⟩
def cert_26267 : Cert := ⟨26267, 2, [(2, 1, cert_2), (23, 1, cert_23), (571, 1, cert_571)]⟩
def cert_26293 : Cert := ⟨26293, 6, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (313, 1, cert_313)]⟩
def cert_26297 : Cert := ⟨26297, 3, [(2, 3, cert_2), (19, 1, cert_19), (173, 1, cert_173)]⟩
def cert_26309 : Cert := ⟨26309, 2, [(2, 2, cert_2), (6577, 1, cert_6577)]⟩
def cert_26317 : Cert := ⟨26317, 6, [(2, 2, cert_2), (3, 2, cert_3), (17, 1, cert_17), (43, 1, cert_43)]⟩
def cert_26321 : Cert := ⟨26321, 3, [(2, 4, cert_2), (5, 1, cert_5), (7, 1, cert_7), (47, 1, cert_47)]⟩
def cert_26339 : Cert := ⟨26339, 2, [(2, 1, cert_2), (13, 1, cert_13), (1013, 1, cert_1013)]⟩
def cert_26347 : Cert := ⟨26347, 3, [(2, 1, cert_2), (3, 1, cert_3), (4391, 1, cert_4391)]⟩
def cert_26357 : Cert := ⟨26357, 2, [(2, 2, cert_2), (11, 1, cert_11), (599, 1, cert_599)]⟩
def cert_26371 : Cert := ⟨26371, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (293, 1, cert_293)]⟩
def cert_26387 : Cert := ⟨26387, 2, [(2, 1, cert_2), (79, 1, cert_79), (167, 1, cert_167)]⟩
def cert_26393 : Cert := ⟨26393, 3, [(2, 3, cert_2), (3299, 1, cert_3299)]⟩
def cert_26399 : Cert := ⟨26399, 7, [(2, 1, cert_2), (67, 1, cert_67), (197, 1, cert_197)]⟩
def cert_26407 : Cert := ⟨26407, 5, [(2, 1, cert_2), (3, 4, cert_3), (163, 1, cert_163)]⟩
def cert_26417 : Cert := ⟨26417, 3, [(2, 4, cert_2), (13, 1, cert_13), (127, 1, cert_127)]⟩
def cert_26423 : Cert := ⟨26423, 5, [(2, 1, cert_2), (11, 1, cert_11), (1201, 1, cert_1201)]⟩
def cert_26431 : Cert := ⟨26431, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (881, 1, cert_881)]⟩
def cert_26437 : Cert := ⟨26437, 5, [(2, 2, cert_2), (3, 1, cert_3), (2203, 1, cert_2203)]⟩
def cert_26449 : Cert := ⟨26449, 7, [(2, 4, cert_2), (3, 1, cert_3), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_26459 : Cert := ⟨26459, 2, [(2, 1, cert_2), (13229, 1, cert_13229)]⟩
def cert_26479 : Cert := ⟨26479, 3, [(2, 1, cert_2), (3, 2, cert_3), (1471, 1, cert_1471)]⟩
def cert_26489 : Cert := ⟨26489, 3, [(2, 3, cert_2), (7, 1, cert_7), (11, 1, cert_11), (43, 1, cert_43)]⟩
def cert_26501 : Cert := ⟨26501, 2, [(2, 2, cert_2), (5, 3, cert_5), (53, 1, cert_53)]⟩
def cert_26513 : Cert := ⟨26513, 3, [(2, 4, cert_2), (1657, 1, cert_1657)]⟩
def cert_26539 : Cert := ⟨26539, 2, [(2, 1, cert_2), (3, 1, cert_3), (4423, 1, cert_4423)]⟩
def cert_26557 : Cert := ⟨26557, 2, [(2, 2, cert_2), (3, 1, cert_3), (2213, 1, cert_2213)]⟩
def cert_26561 : Cert := ⟨26561, 3, [(2, 6, cert_2), (5, 1, cert_5), (83, 1, cert_83)]⟩
def cert_26573 : Cert := ⟨26573, 2, [(2, 2, cert_2), (7, 1, cert_7), (13, 1, cert_13), (73, 1, cert_73)]⟩
def cert_26591 : Cert := ⟨26591, 22, [(2, 1, cert_2), (5, 1, cert_5), (2659, 1, cert_2659)]⟩
def cert_26597 : Cert := ⟨26597, 2, [(2, 2, cert_2), (61, 1, cert_61), (109, 1, cert_109)]⟩
def cert_26627 : Cert := ⟨26627, 2, [(2, 1, cert_2), (13313, 1, cert_13313)]⟩
def cert_26633 : Cert := ⟨26633, 3, [(2, 3, cert_2), (3329, 1, cert_3329)]⟩
def cert_26641 : Cert := ⟨26641, 7, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (37, 1, cert_37)]⟩
def cert_26647 : Cert := ⟨26647, 3, [(2, 1, cert_2), (3, 1, cert_3), (4441, 1, cert_4441)]⟩
def cert_26669 : Cert := ⟨26669, 2, [(2, 2, cert_2), (59, 1, cert_59), (113, 1, cert_113)]⟩
def cert_26681 : Cert := ⟨26681, 6, [(2, 3, cert_2), (5, 1, cert_5), (23, 1, cert_23), (29, 1, cert_29)]⟩
def cert_26683 : Cert := ⟨26683, 2, [(2, 1, cert_2), (3, 1, cert_3), (4447, 1, cert_4447)]⟩
def cert_26687 : Cert := ⟨26687, 5, [(2, 1, cert_2), (11, 1, cert_11), (1213, 1, cert_1213)]⟩
def cert_26693 : Cert := ⟨26693, 2, [(2, 2, cert_2), (6673, 1, cert_6673)]⟩
def cert_26699 : Cert := ⟨26699, 2, [(2, 1, cert_2), (7, 1, cert_7), (1907, 1, cert_1907)]⟩
def cert_26701 : Cert := ⟨26701, 22, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (89, 1, cert_89)]⟩
def cert_26711 : Cert := ⟨26711, 11, [(2, 1, cert_2), (5, 1, cert_5), (2671, 1, cert_2671)]⟩
def cert_26713 : Cert := ⟨26713, 10, [(2, 3, cert_2), (3, 2, cert_3), (7, 1, cert_7), (53, 1, cert_53)]⟩
def cert_26717 : Cert := ⟨26717, 2, [(2, 2, cert_2), (6679, 1, cert_6679)]⟩
def cert_26723 : Cert := ⟨26723, 2, [(2, 1, cert_2), (31, 1, cert_31), (431, 1, cert_431)]⟩
def cert_26729 : Cert := ⟨26729, 3, [(2, 3, cert_2), (13, 1, cert_13), (257, 1, cert_257)]⟩
def cert_26731 : Cert := ⟨26731, 3, [(2, 1, cert_2), (3, 5, cert_3), (5, 1, cert_5), (11, 1, cert_11)]⟩
def cert_26737 : Cert := ⟨26737, 10, [(2, 4, cert_2), (3, 1, cert_3), (557, 1, cert_557)]⟩
def cert_26759 : Cert := ⟨26759, 13, [(2, 1, cert_2), (17, 1, cert_17), (787, 1, cert_787)]⟩
def cert_26777 : Cert := ⟨26777, 3, [(2, 3, cert_2), (3347, 1, cert_3347)]⟩
def cert_26783 : Cert := ⟨26783, 5, [(2, 1, cert_2), (7, 1, cert_7), (1913, 1, cert_1913)]⟩
def cert_26801 : Cert := ⟨26801, 3, [(2, 4, cert_2), (5, 2, cert_5), (67, 1, cert_67)]⟩
def cert_26813 : Cert := ⟨26813, 2, [(2, 2, cert_2), (6703, 1, cert_6703)]⟩
def cert_26821 : Cert := ⟨26821, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (149, 1, cert_149)]⟩
def cert_26833 : Cert := ⟨26833, 5, [(2, 4, cert_2), (3, 1, cert_3), (13, 1, cert_13), (43, 1, cert_43)]⟩
def cert_26839 : Cert := ⟨26839, 3, [(2, 1, cert_2), (3, 3, cert_3), (7, 1, cert_7), (71, 1, cert_71)]⟩
def cert_26849 : Cert := ⟨26849, 3, [(2, 5, cert_2), (839, 1, cert_839)]⟩
def cert_26861 : Cert := ⟨26861, 2, [(2, 2, cert_2), (5, 1, cert_5), (17, 1, cert_17), (79, 1, cert_79)]⟩
def cert_26863 : Cert := ⟨26863, 5, [(2, 1, cert_2), (3, 1, cert_3), (11, 2, cert_11), (37, 1, cert_37)]⟩
def cert_26879 : Cert := ⟨26879, 13, [(2, 1, cert_2), (89, 1, cert_89), (151, 1, cert_151)]⟩
def cert_26881 : Cert := ⟨26881, 11, [(2, 8, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7)]⟩
def cert_26891 : Cert := ⟨26891, 6, [(2, 1, cert_2), (5, 1, cert_5), (2689, 1, cert_2689)]⟩
def cert_26893 : Cert := ⟨26893, 5, [(2, 2, cert_2), (3, 4, cert_3), (83, 1, cert_83)]⟩
def cert_26903 : Cert := ⟨26903, 5, [(2, 1, cert_2), (13451, 1, cert_13451)]⟩
def cert_26921 : Cert := ⟨26921, 13, [(2, 3, cert_2), (5, 1, cert_5), (673, 1, cert_673)]⟩
def cert_26927 : Cert := ⟨26927, 5, [(2, 1, cert_2), (13463, 1, cert_13463)]⟩
def cert_26947 : Cert := ⟨26947, 2, [(2, 1, cert_2), (3, 3, cert_3), (499, 1, cert_499)]⟩
def cert_26951 : Cert := ⟨26951, 7, [(2, 1, cert_2), (5, 2, cert_5), (7, 2, cert_7), (11, 1, cert_11)]⟩
def cert_26953 : Cert := ⟨26953, 7, [(2, 3, cert_2), (3, 1, cert_3), (1123, 1, cert_1123)]⟩
def cert_26959 : Cert := ⟨26959, 6, [(2, 1, cert_2), (3, 1, cert_3), (4493, 1, cert_4493)]⟩
def cert_26981 : Cert := ⟨26981, 3, [(2, 2, cert_2), (5, 1, cert_5), (19, 1, cert_19), (71, 1, cert_71)]⟩
def cert_26987 : Cert := ⟨26987, 2, [(2, 1, cert_2), (103, 1, cert_103), (131, 1, cert_131)]⟩
def cert_26993 : Cert := ⟨26993, 3, [(2, 4, cert_2), (7, 1, cert_7), (241, 1, cert_241)]⟩
def cert_27011 : Cert := ⟨27011, 2, [(2, 1, cert_2), (5, 1, cert_5), (37, 1, cert_37), (73, 1, cert_73)]⟩
def cert_27017 : Cert := ⟨27017, 5, [(2, 3, cert_2), (11, 1, cert_11), (307, 1, cert_307)]⟩
def cert_27031 : Cert := ⟨27031, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (53, 1, cert_53)]⟩
def cert_27043 : Cert := ⟨27043, 2, [(2, 1, cert_2), (3, 1, cert_3), (4507, 1, cert_4507)]⟩
def cert_27059 : Cert := ⟨27059, 2, [(2, 1, cert_2), (83, 1, cert_83), (163, 1, cert_163)]⟩
def cert_27061 : Cert := ⟨27061, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (41, 1, cert_41)]⟩
def cert_27067 : Cert := ⟨27067, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (347, 1, cert_347)]⟩
def cert_27073 : Cert := ⟨27073, 5, [(2, 6, cert_2), (3, 2, cert_3), (47, 1, cert_47)]⟩
def cert_27077 : Cert := ⟨27077, 2, [(2, 2, cert_2), (7, 1, cert_7), (967, 1, cert_967)]⟩
def cert_27091 : Cert := ⟨27091, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (43, 1, cert_43)]⟩
def cert_27103 : Cert := ⟨27103, 3, [(2, 1, cert_2), (3, 1, cert_3), (4517, 1, cert_4517)]⟩
def cert_27107 : Cert := ⟨27107, 2, [(2, 1, cert_2), (13553, 1, cert_13553)]⟩
def cert_27109 : Cert := ⟨27109, 7, [(2, 2, cert_2), (3, 3, cert_3), (251, 1, cert_251)]⟩
def cert_27127 : Cert := ⟨27127, 3, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (137, 1, cert_137)]⟩
def cert_27143 : Cert := ⟨27143, 5, [(2, 1, cert_2), (41, 1, cert_41), (331, 1, cert_331)]⟩
def cert_27179 : Cert := ⟨27179, 2, [(2, 1, cert_2), (107, 1, cert_107), (127, 1, cert_127)]⟩
def cert_27191 : Cert := ⟨27191, 26, [(2, 1, cert_2), (5, 1, cert_5), (2719, 1, cert_2719)]⟩
def cert_27197 : Cert := ⟨27197, 2, [(2, 2, cert_2), (13, 1, cert_13), (523, 1, cert_523)]⟩
def cert_27211 : Cert := ⟨27211, 10, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (907, 1, cert_907)]⟩
def cert_27239 : Cert := ⟨27239, 7, [(2, 1, cert_2), (13619, 1, cert_13619)]⟩
def cert_27241 : Cert := ⟨27241, 17, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (227, 1, cert_227)]⟩
def cert_27253 : Cert := ⟨27253, 2, [(2, 2, cert_2), (3, 2, cert_3), (757, 1, cert_757)]⟩
def cert_27259 : Cert := ⟨27259, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (59, 1, cert_59)]⟩
def cert_27271 : Cert := ⟨27271, 6, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (101, 1, cert_101)]⟩
def cert_27277 : Cert := ⟨27277, 6, [(2, 2, cert_2), (3, 1, cert_3), (2273, 1, cert_2273)]⟩
def cert_27281 : Cert := ⟨27281, 6, [(2, 4, cert_2), (5, 1, cert_5), (11, 1, cert_11), (31, 1, cert_31)]⟩
def cert_27283 : Cert := ⟨27283, 5, [(2, 1, cert_2), (3, 1, cert_3), (4547, 1, cert_4547)]⟩
def cert_27299 : Cert := ⟨27299, 2, [(2, 1, cert_2), (13649, 1, cert_13649)]⟩
def cert_27329 : Cert := ⟨27329, 3, [(2, 6, cert_2), (7, 1, cert_7), (61, 1, cert_61)]⟩
def cert_27337 : Cert := ⟨27337, 5, [(2, 3, cert_2), (3, 1, cert_3), (17, 1, cert_17), (67, 1, cert_67)]⟩
def cert_27361 : Cert := ⟨27361, 7, [(2, 5, cert_2), (3, 2, cert_3), (5, 1, cert_5), (19, 1, cert_19)]⟩
def cert_27367 : Cert := ⟨27367, 3, [(2, 1, cert_2), (3, 1, cert_3), (4561, 1, cert_4561)]⟩
def cert_27397 : Cert := ⟨27397, 2, [(2, 2, cert_2), (3, 2, cert_3), (761, 1, cert_761)]⟩
def cert_27407 : Cert := ⟨27407, 5, [(2, 1, cert_2), (71, 1, cert_71), (193, 1, cert_193)]⟩
def cert_27409 : Cert := ⟨27409, 13, [(2, 4, cert_2), (3, 1, cert_3), (571, 1, cert_571)]⟩
def cert_27427 : Cert := ⟨27427, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (653, 1, cert_653)]⟩
def cert_27431 : Cert := ⟨27431, 17, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (211, 1, cert_211)]⟩
def cert_27437 : Cert := ⟨27437, 2, [(2, 2, cert_2), (19, 3, cert_19)]⟩
def cert_27449 : Cert := ⟨27449, 3, [(2, 3, cert_2), (47, 1, cert_47), (73, 1, cert_73)]⟩
def cert_27457 : Cert := ⟨27457, 7, [(2, 6, cert_2), (3, 1, cert_3), (11, 1, cert_11), (13, 1, cert_13)]⟩
def cert_27479 : Cert := ⟨27479, 7, [(2, 1, cert_2), (11, 1, cert_11), (1249, 1, cert_1249)]⟩
def cert_27481 : Cert := ⟨27481, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (229, 1, cert_229)]⟩
def cert_27487 : Cert := ⟨27487, 3, [(2, 1, cert_2), (3, 3, cert_3), (509, 1, cert_509)]⟩
def cert_27509 : Cert := ⟨27509, 2, [(2, 2, cert_2), (13, 1, cert_13), (23, 2, cert_23)]⟩
def cert_27527 : Cert := ⟨27527, 5, [(2, 1, cert_2), (13763, 1, cert_13763)]⟩
def cert_27529 : Cert := ⟨27529, 7, [(2, 3, cert_2), (3, 1, cert_3), (31, 1, cert_31), (37, 1, cert_37)]⟩
def cert_27539 : Cert := ⟨27539, 2, [(2, 1, cert_2), (7, 2, cert_7), (281, 1, cert_281)]⟩
def cert_27541 : Cert := ⟨27541, 19, [(2, 2, cert_2), (3, 4, cert_3), (5, 1, cert_5), (17, 1, cert_17)]⟩
def cert_27551 : Cert := ⟨27551, 17, [(2, 1, cert_2), (5, 2, cert_5), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_27581 : Cert := ⟨27581, 2, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (197, 1, cert_197)]⟩
def cert_27583 : Cert := ⟨27583, 3, [(2, 1, cert_2), (3, 1, cert_3), (4597, 1, cert_4597)]⟩
def cert_27611 : Cert := ⟨27611, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (251, 1, cert_251)]⟩
def cert_27617 : Cert := ⟨27617, 3, [(2, 5, cert_2), (863, 1, cert_863)]⟩
theorem prime_17393 : Nat.Prime 17393 := prime_of_valid (c := cert_17393) (by decide)
theorem prime_17401 : Nat.Prime 17401 := prime_of_valid (c := cert_17401) (by decide)
theorem prime_17417 : Nat.Prime 17417 := prime_of_valid (c := cert_17417) (by decide)
theorem prime_17419 : Nat.Prime 17419 := prime_of_valid (c := cert_17419) (by decide)
theorem prime_17431 : Nat.Prime 17431 := prime_of_valid (c := cert_17431) (by decide)
theorem prime_17443 : Nat.Prime 17443 := prime_of_valid (c := cert_17443) (by decide)
theorem prime_17449 : Nat.Prime 17449 := prime_of_valid (c := cert_17449) (by decide)
theorem prime_17467 : Nat.Prime 17467 := prime_of_valid (c := cert_17467) (by decide)
theorem prime_17471 : Nat.Prime 17471 := prime_of_valid (c := cert_17471) (by decide)
theorem prime_17477 : Nat.Prime 17477 := prime_of_valid (c := cert_17477) (by decide)
theorem prime_17483 : Nat.Prime 17483 := prime_of_valid (c := cert_17483) (by decide)
theorem prime_17489 : Nat.Prime 17489 := prime_of_valid (c := cert_17489) (by decide)
theorem prime_17491 : Nat.Prime 17491 := prime_of_valid (c := cert_17491) (by decide)
theorem prime_17497 : Nat.Prime 17497 := prime_of_valid (c := cert_17497) (by decide)
theorem prime_17509 : Nat.Prime 17509 := prime_of_valid (c := cert_17509) (by decide)
theorem prime_17519 : Nat.Prime 17519 := prime_of_valid (c := cert_17519) (by decide)
theorem prime_17539 : Nat.Prime 17539 := prime_of_valid (c := cert_17539) (by decide)
theorem prime_17551 : Nat.Prime 17551 := prime_of_valid (c := cert_17551) (by decide)
theorem prime_17569 : Nat.Prime 17569 := prime_of_valid (c := cert_17569) (by decide)
theorem prime_17573 : Nat.Prime 17573 := prime_of_valid (c := cert_17573) (by decide)
theorem prime_17579 : Nat.Prime 17579 := prime_of_valid (c := cert_17579) (by decide)
theorem prime_17581 : Nat.Prime 17581 := prime_of_valid (c := cert_17581) (by decide)
theorem prime_17597 : Nat.Prime 17597 := prime_of_valid (c := cert_17597) (by decide)
theorem prime_17599 : Nat.Prime 17599 := prime_of_valid (c := cert_17599) (by decide)
theorem prime_17609 : Nat.Prime 17609 := prime_of_valid (c := cert_17609) (by decide)
theorem prime_17623 : Nat.Prime 17623 := prime_of_valid (c := cert_17623) (by decide)
theorem prime_17627 : Nat.Prime 17627 := prime_of_valid (c := cert_17627) (by decide)
theorem prime_17657 : Nat.Prime 17657 := prime_of_valid (c := cert_17657) (by decide)
theorem prime_17659 : Nat.Prime 17659 := prime_of_valid (c := cert_17659) (by decide)
theorem prime_17669 : Nat.Prime 17669 := prime_of_valid (c := cert_17669) (by decide)
theorem prime_17681 : Nat.Prime 17681 := prime_of_valid (c := cert_17681) (by decide)
theorem prime_17683 : Nat.Prime 17683 := prime_of_valid (c := cert_17683) (by decide)
theorem prime_17707 : Nat.Prime 17707 := prime_of_valid (c := cert_17707) (by decide)
theorem prime_17713 : Nat.Prime 17713 := prime_of_valid (c := cert_17713) (by decide)
theorem prime_17729 : Nat.Prime 17729 := prime_of_valid (c := cert_17729) (by decide)
theorem prime_17737 : Nat.Prime 17737 := prime_of_valid (c := cert_17737) (by decide)
theorem prime_17747 : Nat.Prime 17747 := prime_of_valid (c := cert_17747) (by decide)
theorem prime_17749 : Nat.Prime 17749 := prime_of_valid (c := cert_17749) (by decide)
theorem prime_17761 : Nat.Prime 17761 := prime_of_valid (c := cert_17761) (by decide)
theorem prime_17783 : Nat.Prime 17783 := prime_of_valid (c := cert_17783) (by decide)
theorem prime_17789 : Nat.Prime 17789 := prime_of_valid (c := cert_17789) (by decide)
theorem prime_17791 : Nat.Prime 17791 := prime_of_valid (c := cert_17791) (by decide)
theorem prime_17807 : Nat.Prime 17807 := prime_of_valid (c := cert_17807) (by decide)
theorem prime_17827 : Nat.Prime 17827 := prime_of_valid (c := cert_17827) (by decide)
theorem prime_17837 : Nat.Prime 17837 := prime_of_valid (c := cert_17837) (by decide)
theorem prime_17839 : Nat.Prime 17839 := prime_of_valid (c := cert_17839) (by decide)
theorem prime_17851 : Nat.Prime 17851 := prime_of_valid (c := cert_17851) (by decide)
theorem prime_17863 : Nat.Prime 17863 := prime_of_valid (c := cert_17863) (by decide)
theorem prime_17881 : Nat.Prime 17881 := prime_of_valid (c := cert_17881) (by decide)
theorem prime_17891 : Nat.Prime 17891 := prime_of_valid (c := cert_17891) (by decide)
theorem prime_17903 : Nat.Prime 17903 := prime_of_valid (c := cert_17903) (by decide)
theorem prime_17909 : Nat.Prime 17909 := prime_of_valid (c := cert_17909) (by decide)
theorem prime_17911 : Nat.Prime 17911 := prime_of_valid (c := cert_17911) (by decide)
theorem prime_17921 : Nat.Prime 17921 := prime_of_valid (c := cert_17921) (by decide)
theorem prime_17923 : Nat.Prime 17923 := prime_of_valid (c := cert_17923) (by decide)
theorem prime_17929 : Nat.Prime 17929 := prime_of_valid (c := cert_17929) (by decide)
theorem prime_17939 : Nat.Prime 17939 := prime_of_valid (c := cert_17939) (by decide)
theorem prime_17957 : Nat.Prime 17957 := prime_of_valid (c := cert_17957) (by decide)
theorem prime_17959 : Nat.Prime 17959 := prime_of_valid (c := cert_17959) (by decide)
theorem prime_17971 : Nat.Prime 17971 := prime_of_valid (c := cert_17971) (by decide)
theorem prime_17977 : Nat.Prime 17977 := prime_of_valid (c := cert_17977) (by decide)
theorem prime_17981 : Nat.Prime 17981 := prime_of_valid (c := cert_17981) (by decide)
theorem prime_17987 : Nat.Prime 17987 := prime_of_valid (c := cert_17987) (by decide)
theorem prime_17989 : Nat.Prime 17989 := prime_of_valid (c := cert_17989) (by decide)
theorem prime_18013 : Nat.Prime 18013 := prime_of_valid (c := cert_18013) (by decide)
theorem prime_18041 : Nat.Prime 18041 := prime_of_valid (c := cert_18041) (by decide)
theorem prime_18043 : Nat.Prime 18043 := prime_of_valid (c := cert_18043) (by decide)
theorem prime_18047 : Nat.Prime 18047 := prime_of_valid (c := cert_18047) (by decide)
theorem prime_18049 : Nat.Prime 18049 := prime_of_valid (c := cert_18049) (by decide)
theorem prime_18059 : Nat.Prime 18059 := prime_of_valid (c := cert_18059) (by decide)
theorem prime_18061 : Nat.Prime 18061 := prime_of_valid (c := cert_18061) (by decide)
theorem prime_18077 : Nat.Prime 18077 := prime_of_valid (c := cert_18077) (by decide)
theorem prime_18089 : Nat.Prime 18089 := prime_of_valid (c := cert_18089) (by decide)
theorem prime_18097 : Nat.Prime 18097 := prime_of_valid (c := cert_18097) (by decide)
theorem prime_18119 : Nat.Prime 18119 := prime_of_valid (c := cert_18119) (by decide)
theorem prime_18121 : Nat.Prime 18121 := prime_of_valid (c := cert_18121) (by decide)
theorem prime_18127 : Nat.Prime 18127 := prime_of_valid (c := cert_18127) (by decide)
theorem prime_18131 : Nat.Prime 18131 := prime_of_valid (c := cert_18131) (by decide)
theorem prime_18133 : Nat.Prime 18133 := prime_of_valid (c := cert_18133) (by decide)
theorem prime_18143 : Nat.Prime 18143 := prime_of_valid (c := cert_18143) (by decide)
theorem prime_18149 : Nat.Prime 18149 := prime_of_valid (c := cert_18149) (by decide)
theorem prime_18169 : Nat.Prime 18169 := prime_of_valid (c := cert_18169) (by decide)
theorem prime_18181 : Nat.Prime 18181 := prime_of_valid (c := cert_18181) (by decide)
theorem prime_18191 : Nat.Prime 18191 := prime_of_valid (c := cert_18191) (by decide)
theorem prime_18199 : Nat.Prime 18199 := prime_of_valid (c := cert_18199) (by decide)
theorem prime_18211 : Nat.Prime 18211 := prime_of_valid (c := cert_18211) (by decide)
theorem prime_18217 : Nat.Prime 18217 := prime_of_valid (c := cert_18217) (by decide)
theorem prime_18223 : Nat.Prime 18223 := prime_of_valid (c := cert_18223) (by decide)
theorem prime_18229 : Nat.Prime 18229 := prime_of_valid (c := cert_18229) (by decide)
theorem prime_18233 : Nat.Prime 18233 := prime_of_valid (c := cert_18233) (by decide)
theorem prime_18251 : Nat.Prime 18251 := prime_of_valid (c := cert_18251) (by decide)
theorem prime_18253 : Nat.Prime 18253 := prime_of_valid (c := cert_18253) (by decide)
theorem prime_18257 : Nat.Prime 18257 := prime_of_valid (c := cert_18257) (by decide)
theorem prime_18269 : Nat.Prime 18269 := prime_of_valid (c := cert_18269) (by decide)
theorem prime_18287 : Nat.Prime 18287 := prime_of_valid (c := cert_18287) (by decide)
theorem prime_18289 : Nat.Prime 18289 := prime_of_valid (c := cert_18289) (by decide)
theorem prime_18301 : Nat.Prime 18301 := prime_of_valid (c := cert_18301) (by decide)
theorem prime_18307 : Nat.Prime 18307 := prime_of_valid (c := cert_18307) (by decide)
theorem prime_18311 : Nat.Prime 18311 := prime_of_valid (c := cert_18311) (by decide)
theorem prime_18313 : Nat.Prime 18313 := prime_of_valid (c := cert_18313) (by decide)
theorem prime_18329 : Nat.Prime 18329 := prime_of_valid (c := cert_18329) (by decide)
theorem prime_18341 : Nat.Prime 18341 := prime_of_valid (c := cert_18341) (by decide)
theorem prime_18353 : Nat.Prime 18353 := prime_of_valid (c := cert_18353) (by decide)
theorem prime_18367 : Nat.Prime 18367 := prime_of_valid (c := cert_18367) (by decide)
theorem prime_18371 : Nat.Prime 18371 := prime_of_valid (c := cert_18371) (by decide)
theorem prime_18379 : Nat.Prime 18379 := prime_of_valid (c := cert_18379) (by decide)
theorem prime_18397 : Nat.Prime 18397 := prime_of_valid (c := cert_18397) (by decide)
theorem prime_18401 : Nat.Prime 18401 := prime_of_valid (c := cert_18401) (by decide)
theorem prime_18413 : Nat.Prime 18413 := prime_of_valid (c := cert_18413) (by decide)
theorem prime_18427 : Nat.Prime 18427 := prime_of_valid (c := cert_18427) (by decide)
theorem prime_18433 : Nat.Prime 18433 := prime_of_valid (c := cert_18433) (by decide)
theorem prime_18439 : Nat.Prime 18439 := prime_of_valid (c := cert_18439) (by decide)
theorem prime_18443 : Nat.Prime 18443 := prime_of_valid (c := cert_18443) (by decide)
theorem prime_18451 : Nat.Prime 18451 := prime_of_valid (c := cert_18451) (by decide)
theorem prime_18457 : Nat.Prime 18457 := prime_of_valid (c := cert_18457) (by decide)
theorem prime_18461 : Nat.Prime 18461 := prime_of_valid (c := cert_18461) (by decide)
theorem prime_18481 : Nat.Prime 18481 := prime_of_valid (c := cert_18481) (by decide)
theorem prime_18493 : Nat.Prime 18493 := prime_of_valid (c := cert_18493) (by decide)
theorem prime_18503 : Nat.Prime 18503 := prime_of_valid (c := cert_18503) (by decide)
theorem prime_18517 : Nat.Prime 18517 := prime_of_valid (c := cert_18517) (by decide)
theorem prime_18521 : Nat.Prime 18521 := prime_of_valid (c := cert_18521) (by decide)
theorem prime_18523 : Nat.Prime 18523 := prime_of_valid (c := cert_18523) (by decide)
theorem prime_18539 : Nat.Prime 18539 := prime_of_valid (c := cert_18539) (by decide)
theorem prime_18541 : Nat.Prime 18541 := prime_of_valid (c := cert_18541) (by decide)
theorem prime_18553 : Nat.Prime 18553 := prime_of_valid (c := cert_18553) (by decide)
theorem prime_18583 : Nat.Prime 18583 := prime_of_valid (c := cert_18583) (by decide)
theorem prime_18587 : Nat.Prime 18587 := prime_of_valid (c := cert_18587) (by decide)
theorem prime_18593 : Nat.Prime 18593 := prime_of_valid (c := cert_18593) (by decide)
theorem prime_18617 : Nat.Prime 18617 := prime_of_valid (c := cert_18617) (by decide)
theorem prime_18637 : Nat.Prime 18637 := prime_of_valid (c := cert_18637) (by decide)
theorem prime_18661 : Nat.Prime 18661 := prime_of_valid (c := cert_18661) (by decide)
theorem prime_18671 : Nat.Prime 18671 := prime_of_valid (c := cert_18671) (by decide)
theorem prime_18679 : Nat.Prime 18679 := prime_of_valid (c := cert_18679) (by decide)
theorem prime_18691 : Nat.Prime 18691 := prime_of_valid (c := cert_18691) (by decide)
theorem prime_18701 : Nat.Prime 18701 := prime_of_valid (c := cert_18701) (by decide)
theorem prime_18713 : Nat.Prime 18713 := prime_of_valid (c := cert_18713) (by decide)
theorem prime_18719 : Nat.Prime 18719 := prime_of_valid (c := cert_18719) (by decide)
theorem prime_18731 : Nat.Prime 18731 := prime_of_valid (c := cert_18731) (by decide)
theorem prime_18743 : Nat.Prime 18743 := prime_of_valid (c := cert_18743) (by decide)
theorem prime_18749 : Nat.Prime 18749 := prime_of_valid (c := cert_18749) (by decide)
theorem prime_18757 : Nat.Prime 18757 := prime_of_valid (c := cert_18757) (by decide)
theorem prime_18773 : Nat.Prime 18773 := prime_of_valid (c := cert_18773) (by decide)
theorem prime_18787 : Nat.Prime 18787 := prime_of_valid (c := cert_18787) (by decide)
theorem prime_18793 : Nat.Prime 18793 := prime_of_valid (c := cert_18793) (by decide)
theorem prime_18797 : Nat.Prime 18797 := prime_of_valid (c := cert_18797) (by decide)
theorem prime_18803 : Nat.Prime 18803 := prime_of_valid (c := cert_18803) (by decide)
theorem prime_18839 : Nat.Prime 18839 := prime_of_valid (c := cert_18839) (by decide)
theorem prime_18859 : Nat.Prime 18859 := prime_of_valid (c := cert_18859) (by decide)
theorem prime_18869 : Nat.Prime 18869 := prime_of_valid (c := cert_18869) (by decide)
theorem prime_18899 : Nat.Prime 18899 := prime_of_valid (c := cert_18899) (by decide)
theorem prime_18911 : Nat.Prime 18911 := prime_of_valid (c := cert_18911) (by decide)
theorem prime_18913 : Nat.Prime 18913 := prime_of_valid (c := cert_18913) (by decide)
theorem prime_18917 : Nat.Prime 18917 := prime_of_valid (c := cert_18917) (by decide)
theorem prime_18919 : Nat.Prime 18919 := prime_of_valid (c := cert_18919) (by decide)
theorem prime_18947 : Nat.Prime 18947 := prime_of_valid (c := cert_18947) (by decide)
theorem prime_18959 : Nat.Prime 18959 := prime_of_valid (c := cert_18959) (by decide)
theorem prime_18973 : Nat.Prime 18973 := prime_of_valid (c := cert_18973) (by decide)
theorem prime_18979 : Nat.Prime 18979 := prime_of_valid (c := cert_18979) (by decide)
theorem prime_19001 : Nat.Prime 19001 := prime_of_valid (c := cert_19001) (by decide)
theorem prime_19009 : Nat.Prime 19009 := prime_of_valid (c := cert_19009) (by decide)
theorem prime_19013 : Nat.Prime 19013 := prime_of_valid (c := cert_19013) (by decide)
theorem prime_19031 : Nat.Prime 19031 := prime_of_valid (c := cert_19031) (by decide)
theorem prime_19037 : Nat.Prime 19037 := prime_of_valid (c := cert_19037) (by decide)
theorem prime_19051 : Nat.Prime 19051 := prime_of_valid (c := cert_19051) (by decide)
theorem prime_19069 : Nat.Prime 19069 := prime_of_valid (c := cert_19069) (by decide)
theorem prime_19073 : Nat.Prime 19073 := prime_of_valid (c := cert_19073) (by decide)
theorem prime_19079 : Nat.Prime 19079 := prime_of_valid (c := cert_19079) (by decide)
theorem prime_19081 : Nat.Prime 19081 := prime_of_valid (c := cert_19081) (by decide)
theorem prime_19087 : Nat.Prime 19087 := prime_of_valid (c := cert_19087) (by decide)
theorem prime_19121 : Nat.Prime 19121 := prime_of_valid (c := cert_19121) (by decide)
theorem prime_19139 : Nat.Prime 19139 := prime_of_valid (c := cert_19139) (by decide)
theorem prime_19141 : Nat.Prime 19141 := prime_of_valid (c := cert_19141) (by decide)
theorem prime_19157 : Nat.Prime 19157 := prime_of_valid (c := cert_19157) (by decide)
theorem prime_19163 : Nat.Prime 19163 := prime_of_valid (c := cert_19163) (by decide)
theorem prime_19181 : Nat.Prime 19181 := prime_of_valid (c := cert_19181) (by decide)
theorem prime_19183 : Nat.Prime 19183 := prime_of_valid (c := cert_19183) (by decide)
theorem prime_19207 : Nat.Prime 19207 := prime_of_valid (c := cert_19207) (by decide)
theorem prime_19211 : Nat.Prime 19211 := prime_of_valid (c := cert_19211) (by decide)
theorem prime_19213 : Nat.Prime 19213 := prime_of_valid (c := cert_19213) (by decide)
theorem prime_19219 : Nat.Prime 19219 := prime_of_valid (c := cert_19219) (by decide)
theorem prime_19231 : Nat.Prime 19231 := prime_of_valid (c := cert_19231) (by decide)
theorem prime_19237 : Nat.Prime 19237 := prime_of_valid (c := cert_19237) (by decide)
theorem prime_19249 : Nat.Prime 19249 := prime_of_valid (c := cert_19249) (by decide)
theorem prime_19259 : Nat.Prime 19259 := prime_of_valid (c := cert_19259) (by decide)
theorem prime_19267 : Nat.Prime 19267 := prime_of_valid (c := cert_19267) (by decide)
theorem prime_19273 : Nat.Prime 19273 := prime_of_valid (c := cert_19273) (by decide)
theorem prime_19289 : Nat.Prime 19289 := prime_of_valid (c := cert_19289) (by decide)
theorem prime_19301 : Nat.Prime 19301 := prime_of_valid (c := cert_19301) (by decide)
theorem prime_19309 : Nat.Prime 19309 := prime_of_valid (c := cert_19309) (by decide)
theorem prime_19319 : Nat.Prime 19319 := prime_of_valid (c := cert_19319) (by decide)
theorem prime_19333 : Nat.Prime 19333 := prime_of_valid (c := cert_19333) (by decide)
theorem prime_19373 : Nat.Prime 19373 := prime_of_valid (c := cert_19373) (by decide)
theorem prime_19379 : Nat.Prime 19379 := prime_of_valid (c := cert_19379) (by decide)
theorem prime_19381 : Nat.Prime 19381 := prime_of_valid (c := cert_19381) (by decide)
theorem prime_19387 : Nat.Prime 19387 := prime_of_valid (c := cert_19387) (by decide)
theorem prime_19391 : Nat.Prime 19391 := prime_of_valid (c := cert_19391) (by decide)
theorem prime_19403 : Nat.Prime 19403 := prime_of_valid (c := cert_19403) (by decide)
theorem prime_19417 : Nat.Prime 19417 := prime_of_valid (c := cert_19417) (by decide)
theorem prime_19421 : Nat.Prime 19421 := prime_of_valid (c := cert_19421) (by decide)
theorem prime_19423 : Nat.Prime 19423 := prime_of_valid (c := cert_19423) (by decide)
theorem prime_19427 : Nat.Prime 19427 := prime_of_valid (c := cert_19427) (by decide)
theorem prime_19429 : Nat.Prime 19429 := prime_of_valid (c := cert_19429) (by decide)
theorem prime_19433 : Nat.Prime 19433 := prime_of_valid (c := cert_19433) (by decide)
theorem prime_19441 : Nat.Prime 19441 := prime_of_valid (c := cert_19441) (by decide)
theorem prime_19447 : Nat.Prime 19447 := prime_of_valid (c := cert_19447) (by decide)
theorem prime_19457 : Nat.Prime 19457 := prime_of_valid (c := cert_19457) (by decide)
theorem prime_19463 : Nat.Prime 19463 := prime_of_valid (c := cert_19463) (by decide)
theorem prime_19469 : Nat.Prime 19469 := prime_of_valid (c := cert_19469) (by decide)
theorem prime_19471 : Nat.Prime 19471 := prime_of_valid (c := cert_19471) (by decide)
theorem prime_19477 : Nat.Prime 19477 := prime_of_valid (c := cert_19477) (by decide)
theorem prime_19483 : Nat.Prime 19483 := prime_of_valid (c := cert_19483) (by decide)
theorem prime_19489 : Nat.Prime 19489 := prime_of_valid (c := cert_19489) (by decide)
theorem prime_19501 : Nat.Prime 19501 := prime_of_valid (c := cert_19501) (by decide)
theorem prime_19507 : Nat.Prime 19507 := prime_of_valid (c := cert_19507) (by decide)
theorem prime_19531 : Nat.Prime 19531 := prime_of_valid (c := cert_19531) (by decide)
theorem prime_19541 : Nat.Prime 19541 := prime_of_valid (c := cert_19541) (by decide)
theorem prime_19543 : Nat.Prime 19543 := prime_of_valid (c := cert_19543) (by decide)
theorem prime_19553 : Nat.Prime 19553 := prime_of_valid (c := cert_19553) (by decide)
theorem prime_19559 : Nat.Prime 19559 := prime_of_valid (c := cert_19559) (by decide)
theorem prime_19571 : Nat.Prime 19571 := prime_of_valid (c := cert_19571) (by decide)
theorem prime_19577 : Nat.Prime 19577 := prime_of_valid (c := cert_19577) (by decide)
theorem prime_19583 : Nat.Prime 19583 := prime_of_valid (c := cert_19583) (by decide)
theorem prime_19597 : Nat.Prime 19597 := prime_of_valid (c := cert_19597) (by decide)
theorem prime_19603 : Nat.Prime 19603 := prime_of_valid (c := cert_19603) (by decide)
theorem prime_19609 : Nat.Prime 19609 := prime_of_valid (c := cert_19609) (by decide)
theorem prime_19661 : Nat.Prime 19661 := prime_of_valid (c := cert_19661) (by decide)
theorem prime_19681 : Nat.Prime 19681 := prime_of_valid (c := cert_19681) (by decide)
theorem prime_19687 : Nat.Prime 19687 := prime_of_valid (c := cert_19687) (by decide)
theorem prime_19699 : Nat.Prime 19699 := prime_of_valid (c := cert_19699) (by decide)
theorem prime_19709 : Nat.Prime 19709 := prime_of_valid (c := cert_19709) (by decide)
theorem prime_19717 : Nat.Prime 19717 := prime_of_valid (c := cert_19717) (by decide)
theorem prime_19727 : Nat.Prime 19727 := prime_of_valid (c := cert_19727) (by decide)
theorem prime_19739 : Nat.Prime 19739 := prime_of_valid (c := cert_19739) (by decide)
theorem prime_19751 : Nat.Prime 19751 := prime_of_valid (c := cert_19751) (by decide)
theorem prime_19753 : Nat.Prime 19753 := prime_of_valid (c := cert_19753) (by decide)
theorem prime_19759 : Nat.Prime 19759 := prime_of_valid (c := cert_19759) (by decide)
theorem prime_19763 : Nat.Prime 19763 := prime_of_valid (c := cert_19763) (by decide)
theorem prime_19777 : Nat.Prime 19777 := prime_of_valid (c := cert_19777) (by decide)
theorem prime_19793 : Nat.Prime 19793 := prime_of_valid (c := cert_19793) (by decide)
theorem prime_19801 : Nat.Prime 19801 := prime_of_valid (c := cert_19801) (by decide)
theorem prime_19813 : Nat.Prime 19813 := prime_of_valid (c := cert_19813) (by decide)
theorem prime_19819 : Nat.Prime 19819 := prime_of_valid (c := cert_19819) (by decide)
theorem prime_19841 : Nat.Prime 19841 := prime_of_valid (c := cert_19841) (by decide)
theorem prime_19843 : Nat.Prime 19843 := prime_of_valid (c := cert_19843) (by decide)
theorem prime_19861 : Nat.Prime 19861 := prime_of_valid (c := cert_19861) (by decide)
theorem prime_19867 : Nat.Prime 19867 := prime_of_valid (c := cert_19867) (by decide)
theorem prime_19889 : Nat.Prime 19889 := prime_of_valid (c := cert_19889) (by decide)
theorem prime_19891 : Nat.Prime 19891 := prime_of_valid (c := cert_19891) (by decide)
theorem prime_19913 : Nat.Prime 19913 := prime_of_valid (c := cert_19913) (by decide)
theorem prime_19919 : Nat.Prime 19919 := prime_of_valid (c := cert_19919) (by decide)
theorem prime_19927 : Nat.Prime 19927 := prime_of_valid (c := cert_19927) (by decide)
theorem prime_19937 : Nat.Prime 19937 := prime_of_valid (c := cert_19937) (by decide)
theorem prime_19949 : Nat.Prime 19949 := prime_of_valid (c := cert_19949) (by decide)
theorem prime_19961 : Nat.Prime 19961 := prime_of_valid (c := cert_19961) (by decide)
theorem prime_19963 : Nat.Prime 19963 := prime_of_valid (c := cert_19963) (by decide)
theorem prime_19973 : Nat.Prime 19973 := prime_of_valid (c := cert_19973) (by decide)
theorem prime_19979 : Nat.Prime 19979 := prime_of_valid (c := cert_19979) (by decide)
theorem prime_19991 : Nat.Prime 19991 := prime_of_valid (c := cert_19991) (by decide)
theorem prime_19993 : Nat.Prime 19993 := prime_of_valid (c := cert_19993) (by decide)
theorem prime_19997 : Nat.Prime 19997 := prime_of_valid (c := cert_19997) (by decide)
theorem prime_20011 : Nat.Prime 20011 := prime_of_valid (c := cert_20011) (by decide)
theorem prime_20021 : Nat.Prime 20021 := prime_of_valid (c := cert_20021) (by decide)
theorem prime_20023 : Nat.Prime 20023 := prime_of_valid (c := cert_20023) (by decide)
theorem prime_20029 : Nat.Prime 20029 := prime_of_valid (c := cert_20029) (by decide)
theorem prime_20047 : Nat.Prime 20047 := prime_of_valid (c := cert_20047) (by decide)
theorem prime_20051 : Nat.Prime 20051 := prime_of_valid (c := cert_20051) (by decide)
theorem prime_20063 : Nat.Prime 20063 := prime_of_valid (c := cert_20063) (by decide)
theorem prime_20071 : Nat.Prime 20071 := prime_of_valid (c := cert_20071) (by decide)
theorem prime_20089 : Nat.Prime 20089 := prime_of_valid (c := cert_20089) (by decide)
theorem prime_20101 : Nat.Prime 20101 := prime_of_valid (c := cert_20101) (by decide)
theorem prime_20107 : Nat.Prime 20107 := prime_of_valid (c := cert_20107) (by decide)
theorem prime_20113 : Nat.Prime 20113 := prime_of_valid (c := cert_20113) (by decide)
theorem prime_20117 : Nat.Prime 20117 := prime_of_valid (c := cert_20117) (by decide)
theorem prime_20123 : Nat.Prime 20123 := prime_of_valid (c := cert_20123) (by decide)
theorem prime_20129 : Nat.Prime 20129 := prime_of_valid (c := cert_20129) (by decide)
theorem prime_20143 : Nat.Prime 20143 := prime_of_valid (c := cert_20143) (by decide)
theorem prime_20147 : Nat.Prime 20147 := prime_of_valid (c := cert_20147) (by decide)
theorem prime_20149 : Nat.Prime 20149 := prime_of_valid (c := cert_20149) (by decide)
theorem prime_20161 : Nat.Prime 20161 := prime_of_valid (c := cert_20161) (by decide)
theorem prime_20173 : Nat.Prime 20173 := prime_of_valid (c := cert_20173) (by decide)
theorem prime_20177 : Nat.Prime 20177 := prime_of_valid (c := cert_20177) (by decide)
theorem prime_20183 : Nat.Prime 20183 := prime_of_valid (c := cert_20183) (by decide)
theorem prime_20201 : Nat.Prime 20201 := prime_of_valid (c := cert_20201) (by decide)
theorem prime_20219 : Nat.Prime 20219 := prime_of_valid (c := cert_20219) (by decide)
theorem prime_20231 : Nat.Prime 20231 := prime_of_valid (c := cert_20231) (by decide)
theorem prime_20233 : Nat.Prime 20233 := prime_of_valid (c := cert_20233) (by decide)
theorem prime_20249 : Nat.Prime 20249 := prime_of_valid (c := cert_20249) (by decide)
theorem prime_20261 : Nat.Prime 20261 := prime_of_valid (c := cert_20261) (by decide)
theorem prime_20269 : Nat.Prime 20269 := prime_of_valid (c := cert_20269) (by decide)
theorem prime_20287 : Nat.Prime 20287 := prime_of_valid (c := cert_20287) (by decide)
theorem prime_20297 : Nat.Prime 20297 := prime_of_valid (c := cert_20297) (by decide)
theorem prime_20323 : Nat.Prime 20323 := prime_of_valid (c := cert_20323) (by decide)
theorem prime_20327 : Nat.Prime 20327 := prime_of_valid (c := cert_20327) (by decide)
theorem prime_20333 : Nat.Prime 20333 := prime_of_valid (c := cert_20333) (by decide)
theorem prime_20341 : Nat.Prime 20341 := prime_of_valid (c := cert_20341) (by decide)
theorem prime_20347 : Nat.Prime 20347 := prime_of_valid (c := cert_20347) (by decide)
theorem prime_20353 : Nat.Prime 20353 := prime_of_valid (c := cert_20353) (by decide)
theorem prime_20357 : Nat.Prime 20357 := prime_of_valid (c := cert_20357) (by decide)
theorem prime_20359 : Nat.Prime 20359 := prime_of_valid (c := cert_20359) (by decide)
theorem prime_20369 : Nat.Prime 20369 := prime_of_valid (c := cert_20369) (by decide)
theorem prime_20393 : Nat.Prime 20393 := prime_of_valid (c := cert_20393) (by decide)
theorem prime_20399 : Nat.Prime 20399 := prime_of_valid (c := cert_20399) (by decide)
theorem prime_20407 : Nat.Prime 20407 := prime_of_valid (c := cert_20407) (by decide)
theorem prime_20411 : Nat.Prime 20411 := prime_of_valid (c := cert_20411) (by decide)
theorem prime_20431 : Nat.Prime 20431 := prime_of_valid (c := cert_20431) (by decide)
theorem prime_20441 : Nat.Prime 20441 := prime_of_valid (c := cert_20441) (by decide)
theorem prime_20443 : Nat.Prime 20443 := prime_of_valid (c := cert_20443) (by decide)
theorem prime_20477 : Nat.Prime 20477 := prime_of_valid (c := cert_20477) (by decide)
theorem prime_20479 : Nat.Prime 20479 := prime_of_valid (c := cert_20479) (by decide)
theorem prime_20483 : Nat.Prime 20483 := prime_of_valid (c := cert_20483) (by decide)
theorem prime_20507 : Nat.Prime 20507 := prime_of_valid (c := cert_20507) (by decide)
theorem prime_20509 : Nat.Prime 20509 := prime_of_valid (c := cert_20509) (by decide)
theorem prime_20521 : Nat.Prime 20521 := prime_of_valid (c := cert_20521) (by decide)
theorem prime_20533 : Nat.Prime 20533 := prime_of_valid (c := cert_20533) (by decide)
theorem prime_20543 : Nat.Prime 20543 := prime_of_valid (c := cert_20543) (by decide)
theorem prime_20549 : Nat.Prime 20549 := prime_of_valid (c := cert_20549) (by decide)
theorem prime_20551 : Nat.Prime 20551 := prime_of_valid (c := cert_20551) (by decide)
theorem prime_20563 : Nat.Prime 20563 := prime_of_valid (c := cert_20563) (by decide)
theorem prime_20593 : Nat.Prime 20593 := prime_of_valid (c := cert_20593) (by decide)
theorem prime_20599 : Nat.Prime 20599 := prime_of_valid (c := cert_20599) (by decide)
theorem prime_20611 : Nat.Prime 20611 := prime_of_valid (c := cert_20611) (by decide)
theorem prime_20627 : Nat.Prime 20627 := prime_of_valid (c := cert_20627) (by decide)
theorem prime_20639 : Nat.Prime 20639 := prime_of_valid (c := cert_20639) (by decide)
theorem prime_20641 : Nat.Prime 20641 := prime_of_valid (c := cert_20641) (by decide)
theorem prime_20663 : Nat.Prime 20663 := prime_of_valid (c := cert_20663) (by decide)
theorem prime_20681 : Nat.Prime 20681 := prime_of_valid (c := cert_20681) (by decide)
theorem prime_20693 : Nat.Prime 20693 := prime_of_valid (c := cert_20693) (by decide)
theorem prime_20717 : Nat.Prime 20717 := prime_of_valid (c := cert_20717) (by decide)
theorem prime_20719 : Nat.Prime 20719 := prime_of_valid (c := cert_20719) (by decide)
theorem prime_20731 : Nat.Prime 20731 := prime_of_valid (c := cert_20731) (by decide)
theorem prime_20743 : Nat.Prime 20743 := prime_of_valid (c := cert_20743) (by decide)
theorem prime_20747 : Nat.Prime 20747 := prime_of_valid (c := cert_20747) (by decide)
theorem prime_20749 : Nat.Prime 20749 := prime_of_valid (c := cert_20749) (by decide)
theorem prime_20753 : Nat.Prime 20753 := prime_of_valid (c := cert_20753) (by decide)
theorem prime_20759 : Nat.Prime 20759 := prime_of_valid (c := cert_20759) (by decide)
theorem prime_20771 : Nat.Prime 20771 := prime_of_valid (c := cert_20771) (by decide)
theorem prime_20773 : Nat.Prime 20773 := prime_of_valid (c := cert_20773) (by decide)
theorem prime_20789 : Nat.Prime 20789 := prime_of_valid (c := cert_20789) (by decide)
theorem prime_20807 : Nat.Prime 20807 := prime_of_valid (c := cert_20807) (by decide)
theorem prime_20809 : Nat.Prime 20809 := prime_of_valid (c := cert_20809) (by decide)
theorem prime_20849 : Nat.Prime 20849 := prime_of_valid (c := cert_20849) (by decide)
theorem prime_20857 : Nat.Prime 20857 := prime_of_valid (c := cert_20857) (by decide)
theorem prime_20873 : Nat.Prime 20873 := prime_of_valid (c := cert_20873) (by decide)
theorem prime_20879 : Nat.Prime 20879 := prime_of_valid (c := cert_20879) (by decide)
theorem prime_20887 : Nat.Prime 20887 := prime_of_valid (c := cert_20887) (by decide)
theorem prime_20897 : Nat.Prime 20897 := prime_of_valid (c := cert_20897) (by decide)
theorem prime_20899 : Nat.Prime 20899 := prime_of_valid (c := cert_20899) (by decide)
theorem prime_20903 : Nat.Prime 20903 := prime_of_valid (c := cert_20903) (by decide)
theorem prime_20921 : Nat.Prime 20921 := prime_of_valid (c := cert_20921) (by decide)
theorem prime_20929 : Nat.Prime 20929 := prime_of_valid (c := cert_20929) (by decide)
theorem prime_20939 : Nat.Prime 20939 := prime_of_valid (c := cert_20939) (by decide)
theorem prime_20947 : Nat.Prime 20947 := prime_of_valid (c := cert_20947) (by decide)
theorem prime_20959 : Nat.Prime 20959 := prime_of_valid (c := cert_20959) (by decide)
theorem prime_20963 : Nat.Prime 20963 := prime_of_valid (c := cert_20963) (by decide)
theorem prime_20981 : Nat.Prime 20981 := prime_of_valid (c := cert_20981) (by decide)
theorem prime_20983 : Nat.Prime 20983 := prime_of_valid (c := cert_20983) (by decide)
theorem prime_21001 : Nat.Prime 21001 := prime_of_valid (c := cert_21001) (by decide)
theorem prime_21011 : Nat.Prime 21011 := prime_of_valid (c := cert_21011) (by decide)
theorem prime_21013 : Nat.Prime 21013 := prime_of_valid (c := cert_21013) (by decide)
theorem prime_21017 : Nat.Prime 21017 := prime_of_valid (c := cert_21017) (by decide)
theorem prime_21019 : Nat.Prime 21019 := prime_of_valid (c := cert_21019) (by decide)
theorem prime_21023 : Nat.Prime 21023 := prime_of_valid (c := cert_21023) (by decide)
theorem prime_21031 : Nat.Prime 21031 := prime_of_valid (c := cert_21031) (by decide)
theorem prime_21059 : Nat.Prime 21059 := prime_of_valid (c := cert_21059) (by decide)
theorem prime_21061 : Nat.Prime 21061 := prime_of_valid (c := cert_21061) (by decide)
theorem prime_21067 : Nat.Prime 21067 := prime_of_valid (c := cert_21067) (by decide)
theorem prime_21089 : Nat.Prime 21089 := prime_of_valid (c := cert_21089) (by decide)
theorem prime_21101 : Nat.Prime 21101 := prime_of_valid (c := cert_21101) (by decide)
theorem prime_21107 : Nat.Prime 21107 := prime_of_valid (c := cert_21107) (by decide)
theorem prime_21121 : Nat.Prime 21121 := prime_of_valid (c := cert_21121) (by decide)
theorem prime_21139 : Nat.Prime 21139 := prime_of_valid (c := cert_21139) (by decide)
theorem prime_21143 : Nat.Prime 21143 := prime_of_valid (c := cert_21143) (by decide)
theorem prime_21149 : Nat.Prime 21149 := prime_of_valid (c := cert_21149) (by decide)
theorem prime_21157 : Nat.Prime 21157 := prime_of_valid (c := cert_21157) (by decide)
theorem prime_21163 : Nat.Prime 21163 := prime_of_valid (c := cert_21163) (by decide)
theorem prime_21169 : Nat.Prime 21169 := prime_of_valid (c := cert_21169) (by decide)
theorem prime_21179 : Nat.Prime 21179 := prime_of_valid (c := cert_21179) (by decide)
theorem prime_21187 : Nat.Prime 21187 := prime_of_valid (c := cert_21187) (by decide)
theorem prime_21191 : Nat.Prime 21191 := prime_of_valid (c := cert_21191) (by decide)
theorem prime_21193 : Nat.Prime 21193 := prime_of_valid (c := cert_21193) (by decide)
theorem prime_21211 : Nat.Prime 21211 := prime_of_valid (c := cert_21211) (by decide)
theorem prime_21221 : Nat.Prime 21221 := prime_of_valid (c := cert_21221) (by decide)
theorem prime_21227 : Nat.Prime 21227 := prime_of_valid (c := cert_21227) (by decide)
theorem prime_21247 : Nat.Prime 21247 := prime_of_valid (c := cert_21247) (by decide)
theorem prime_21269 : Nat.Prime 21269 := prime_of_valid (c := cert_21269) (by decide)
theorem prime_21277 : Nat.Prime 21277 := prime_of_valid (c := cert_21277) (by decide)
theorem prime_21283 : Nat.Prime 21283 := prime_of_valid (c := cert_21283) (by decide)
theorem prime_21313 : Nat.Prime 21313 := prime_of_valid (c := cert_21313) (by decide)
theorem prime_21317 : Nat.Prime 21317 := prime_of_valid (c := cert_21317) (by decide)
theorem prime_21319 : Nat.Prime 21319 := prime_of_valid (c := cert_21319) (by decide)
theorem prime_21323 : Nat.Prime 21323 := prime_of_valid (c := cert_21323) (by decide)
theorem prime_21341 : Nat.Prime 21341 := prime_of_valid (c := cert_21341) (by decide)
theorem prime_21347 : Nat.Prime 21347 := prime_of_valid (c := cert_21347) (by decide)
theorem prime_21377 : Nat.Prime 21377 := prime_of_valid (c := cert_21377) (by decide)
theorem prime_21379 : Nat.Prime 21379 := prime_of_valid (c := cert_21379) (by decide)
theorem prime_21383 : Nat.Prime 21383 := prime_of_valid (c := cert_21383) (by decide)
theorem prime_21391 : Nat.Prime 21391 := prime_of_valid (c := cert_21391) (by decide)
theorem prime_21397 : Nat.Prime 21397 := prime_of_valid (c := cert_21397) (by decide)
theorem prime_21401 : Nat.Prime 21401 := prime_of_valid (c := cert_21401) (by decide)
theorem prime_21407 : Nat.Prime 21407 := prime_of_valid (c := cert_21407) (by decide)
theorem prime_21419 : Nat.Prime 21419 := prime_of_valid (c := cert_21419) (by decide)
theorem prime_21433 : Nat.Prime 21433 := prime_of_valid (c := cert_21433) (by decide)
theorem prime_21467 : Nat.Prime 21467 := prime_of_valid (c := cert_21467) (by decide)
theorem prime_21481 : Nat.Prime 21481 := prime_of_valid (c := cert_21481) (by decide)
theorem prime_21487 : Nat.Prime 21487 := prime_of_valid (c := cert_21487) (by decide)
theorem prime_21491 : Nat.Prime 21491 := prime_of_valid (c := cert_21491) (by decide)
theorem prime_21493 : Nat.Prime 21493 := prime_of_valid (c := cert_21493) (by decide)
theorem prime_21499 : Nat.Prime 21499 := prime_of_valid (c := cert_21499) (by decide)
theorem prime_21503 : Nat.Prime 21503 := prime_of_valid (c := cert_21503) (by decide)
theorem prime_21517 : Nat.Prime 21517 := prime_of_valid (c := cert_21517) (by decide)
theorem prime_21521 : Nat.Prime 21521 := prime_of_valid (c := cert_21521) (by decide)
theorem prime_21523 : Nat.Prime 21523 := prime_of_valid (c := cert_21523) (by decide)
theorem prime_21529 : Nat.Prime 21529 := prime_of_valid (c := cert_21529) (by decide)
theorem prime_21557 : Nat.Prime 21557 := prime_of_valid (c := cert_21557) (by decide)
theorem prime_21559 : Nat.Prime 21559 := prime_of_valid (c := cert_21559) (by decide)
theorem prime_21563 : Nat.Prime 21563 := prime_of_valid (c := cert_21563) (by decide)
theorem prime_21569 : Nat.Prime 21569 := prime_of_valid (c := cert_21569) (by decide)
theorem prime_21577 : Nat.Prime 21577 := prime_of_valid (c := cert_21577) (by decide)
theorem prime_21587 : Nat.Prime 21587 := prime_of_valid (c := cert_21587) (by decide)
theorem prime_21589 : Nat.Prime 21589 := prime_of_valid (c := cert_21589) (by decide)
theorem prime_21599 : Nat.Prime 21599 := prime_of_valid (c := cert_21599) (by decide)
theorem prime_21601 : Nat.Prime 21601 := prime_of_valid (c := cert_21601) (by decide)
theorem prime_21611 : Nat.Prime 21611 := prime_of_valid (c := cert_21611) (by decide)
theorem prime_21613 : Nat.Prime 21613 := prime_of_valid (c := cert_21613) (by decide)
theorem prime_21617 : Nat.Prime 21617 := prime_of_valid (c := cert_21617) (by decide)
theorem prime_21647 : Nat.Prime 21647 := prime_of_valid (c := cert_21647) (by decide)
theorem prime_21649 : Nat.Prime 21649 := prime_of_valid (c := cert_21649) (by decide)
theorem prime_21661 : Nat.Prime 21661 := prime_of_valid (c := cert_21661) (by decide)
theorem prime_21673 : Nat.Prime 21673 := prime_of_valid (c := cert_21673) (by decide)
theorem prime_21683 : Nat.Prime 21683 := prime_of_valid (c := cert_21683) (by decide)
theorem prime_21701 : Nat.Prime 21701 := prime_of_valid (c := cert_21701) (by decide)
theorem prime_21713 : Nat.Prime 21713 := prime_of_valid (c := cert_21713) (by decide)
theorem prime_21727 : Nat.Prime 21727 := prime_of_valid (c := cert_21727) (by decide)
theorem prime_21737 : Nat.Prime 21737 := prime_of_valid (c := cert_21737) (by decide)
theorem prime_21739 : Nat.Prime 21739 := prime_of_valid (c := cert_21739) (by decide)
theorem prime_21751 : Nat.Prime 21751 := prime_of_valid (c := cert_21751) (by decide)
theorem prime_21757 : Nat.Prime 21757 := prime_of_valid (c := cert_21757) (by decide)
theorem prime_21767 : Nat.Prime 21767 := prime_of_valid (c := cert_21767) (by decide)
theorem prime_21773 : Nat.Prime 21773 := prime_of_valid (c := cert_21773) (by decide)
theorem prime_21787 : Nat.Prime 21787 := prime_of_valid (c := cert_21787) (by decide)
theorem prime_21799 : Nat.Prime 21799 := prime_of_valid (c := cert_21799) (by decide)
theorem prime_21803 : Nat.Prime 21803 := prime_of_valid (c := cert_21803) (by decide)
theorem prime_21817 : Nat.Prime 21817 := prime_of_valid (c := cert_21817) (by decide)
theorem prime_21821 : Nat.Prime 21821 := prime_of_valid (c := cert_21821) (by decide)
theorem prime_21839 : Nat.Prime 21839 := prime_of_valid (c := cert_21839) (by decide)
theorem prime_21841 : Nat.Prime 21841 := prime_of_valid (c := cert_21841) (by decide)
theorem prime_21851 : Nat.Prime 21851 := prime_of_valid (c := cert_21851) (by decide)
theorem prime_21859 : Nat.Prime 21859 := prime_of_valid (c := cert_21859) (by decide)
theorem prime_21863 : Nat.Prime 21863 := prime_of_valid (c := cert_21863) (by decide)
theorem prime_21871 : Nat.Prime 21871 := prime_of_valid (c := cert_21871) (by decide)
theorem prime_21881 : Nat.Prime 21881 := prime_of_valid (c := cert_21881) (by decide)
theorem prime_21893 : Nat.Prime 21893 := prime_of_valid (c := cert_21893) (by decide)
theorem prime_21911 : Nat.Prime 21911 := prime_of_valid (c := cert_21911) (by decide)
theorem prime_21929 : Nat.Prime 21929 := prime_of_valid (c := cert_21929) (by decide)
theorem prime_21937 : Nat.Prime 21937 := prime_of_valid (c := cert_21937) (by decide)
theorem prime_21943 : Nat.Prime 21943 := prime_of_valid (c := cert_21943) (by decide)
theorem prime_21961 : Nat.Prime 21961 := prime_of_valid (c := cert_21961) (by decide)
theorem prime_21977 : Nat.Prime 21977 := prime_of_valid (c := cert_21977) (by decide)
theorem prime_21991 : Nat.Prime 21991 := prime_of_valid (c := cert_21991) (by decide)
theorem prime_21997 : Nat.Prime 21997 := prime_of_valid (c := cert_21997) (by decide)
theorem prime_22003 : Nat.Prime 22003 := prime_of_valid (c := cert_22003) (by decide)
theorem prime_22013 : Nat.Prime 22013 := prime_of_valid (c := cert_22013) (by decide)
theorem prime_22027 : Nat.Prime 22027 := prime_of_valid (c := cert_22027) (by decide)
theorem prime_22031 : Nat.Prime 22031 := prime_of_valid (c := cert_22031) (by decide)
theorem prime_22037 : Nat.Prime 22037 := prime_of_valid (c := cert_22037) (by decide)
theorem prime_22039 : Nat.Prime 22039 := prime_of_valid (c := cert_22039) (by decide)
theorem prime_22051 : Nat.Prime 22051 := prime_of_valid (c := cert_22051) (by decide)
theorem prime_22063 : Nat.Prime 22063 := prime_of_valid (c := cert_22063) (by decide)
theorem prime_22067 : Nat.Prime 22067 := prime_of_valid (c := cert_22067) (by decide)
theorem prime_22073 : Nat.Prime 22073 := prime_of_valid (c := cert_22073) (by decide)
theorem prime_22079 : Nat.Prime 22079 := prime_of_valid (c := cert_22079) (by decide)
theorem prime_22091 : Nat.Prime 22091 := prime_of_valid (c := cert_22091) (by decide)
theorem prime_22093 : Nat.Prime 22093 := prime_of_valid (c := cert_22093) (by decide)
theorem prime_22109 : Nat.Prime 22109 := prime_of_valid (c := cert_22109) (by decide)
theorem prime_22111 : Nat.Prime 22111 := prime_of_valid (c := cert_22111) (by decide)
theorem prime_22123 : Nat.Prime 22123 := prime_of_valid (c := cert_22123) (by decide)
theorem prime_22129 : Nat.Prime 22129 := prime_of_valid (c := cert_22129) (by decide)
theorem prime_22133 : Nat.Prime 22133 := prime_of_valid (c := cert_22133) (by decide)
theorem prime_22147 : Nat.Prime 22147 := prime_of_valid (c := cert_22147) (by decide)
theorem prime_22153 : Nat.Prime 22153 := prime_of_valid (c := cert_22153) (by decide)
theorem prime_22157 : Nat.Prime 22157 := prime_of_valid (c := cert_22157) (by decide)
theorem prime_22159 : Nat.Prime 22159 := prime_of_valid (c := cert_22159) (by decide)
theorem prime_22171 : Nat.Prime 22171 := prime_of_valid (c := cert_22171) (by decide)
theorem prime_22189 : Nat.Prime 22189 := prime_of_valid (c := cert_22189) (by decide)
theorem prime_22193 : Nat.Prime 22193 := prime_of_valid (c := cert_22193) (by decide)
theorem prime_22229 : Nat.Prime 22229 := prime_of_valid (c := cert_22229) (by decide)
theorem prime_22247 : Nat.Prime 22247 := prime_of_valid (c := cert_22247) (by decide)
theorem prime_22259 : Nat.Prime 22259 := prime_of_valid (c := cert_22259) (by decide)
theorem prime_22271 : Nat.Prime 22271 := prime_of_valid (c := cert_22271) (by decide)
theorem prime_22273 : Nat.Prime 22273 := prime_of_valid (c := cert_22273) (by decide)
theorem prime_22277 : Nat.Prime 22277 := prime_of_valid (c := cert_22277) (by decide)
theorem prime_22279 : Nat.Prime 22279 := prime_of_valid (c := cert_22279) (by decide)
theorem prime_22283 : Nat.Prime 22283 := prime_of_valid (c := cert_22283) (by decide)
theorem prime_22291 : Nat.Prime 22291 := prime_of_valid (c := cert_22291) (by decide)
theorem prime_22303 : Nat.Prime 22303 := prime_of_valid (c := cert_22303) (by decide)
theorem prime_22307 : Nat.Prime 22307 := prime_of_valid (c := cert_22307) (by decide)
theorem prime_22343 : Nat.Prime 22343 := prime_of_valid (c := cert_22343) (by decide)
theorem prime_22349 : Nat.Prime 22349 := prime_of_valid (c := cert_22349) (by decide)
theorem prime_22367 : Nat.Prime 22367 := prime_of_valid (c := cert_22367) (by decide)
theorem prime_22369 : Nat.Prime 22369 := prime_of_valid (c := cert_22369) (by decide)
theorem prime_22381 : Nat.Prime 22381 := prime_of_valid (c := cert_22381) (by decide)
theorem prime_22391 : Nat.Prime 22391 := prime_of_valid (c := cert_22391) (by decide)
theorem prime_22397 : Nat.Prime 22397 := prime_of_valid (c := cert_22397) (by decide)
theorem prime_22409 : Nat.Prime 22409 := prime_of_valid (c := cert_22409) (by decide)
theorem prime_22433 : Nat.Prime 22433 := prime_of_valid (c := cert_22433) (by decide)
theorem prime_22441 : Nat.Prime 22441 := prime_of_valid (c := cert_22441) (by decide)
theorem prime_22447 : Nat.Prime 22447 := prime_of_valid (c := cert_22447) (by decide)
theorem prime_22453 : Nat.Prime 22453 := prime_of_valid (c := cert_22453) (by decide)
theorem prime_22469 : Nat.Prime 22469 := prime_of_valid (c := cert_22469) (by decide)
theorem prime_22481 : Nat.Prime 22481 := prime_of_valid (c := cert_22481) (by decide)
theorem prime_22483 : Nat.Prime 22483 := prime_of_valid (c := cert_22483) (by decide)
theorem prime_22501 : Nat.Prime 22501 := prime_of_valid (c := cert_22501) (by decide)
theorem prime_22511 : Nat.Prime 22511 := prime_of_valid (c := cert_22511) (by decide)
theorem prime_22531 : Nat.Prime 22531 := prime_of_valid (c := cert_22531) (by decide)
theorem prime_22541 : Nat.Prime 22541 := prime_of_valid (c := cert_22541) (by decide)
theorem prime_22543 : Nat.Prime 22543 := prime_of_valid (c := cert_22543) (by decide)
theorem prime_22549 : Nat.Prime 22549 := prime_of_valid (c := cert_22549) (by decide)
theorem prime_22567 : Nat.Prime 22567 := prime_of_valid (c := cert_22567) (by decide)
theorem prime_22571 : Nat.Prime 22571 := prime_of_valid (c := cert_22571) (by decide)
theorem prime_22573 : Nat.Prime 22573 := prime_of_valid (c := cert_22573) (by decide)
theorem prime_22613 : Nat.Prime 22613 := prime_of_valid (c := cert_22613) (by decide)
theorem prime_22619 : Nat.Prime 22619 := prime_of_valid (c := cert_22619) (by decide)
theorem prime_22621 : Nat.Prime 22621 := prime_of_valid (c := cert_22621) (by decide)
theorem prime_22637 : Nat.Prime 22637 := prime_of_valid (c := cert_22637) (by decide)
theorem prime_22639 : Nat.Prime 22639 := prime_of_valid (c := cert_22639) (by decide)
theorem prime_22643 : Nat.Prime 22643 := prime_of_valid (c := cert_22643) (by decide)
theorem prime_22651 : Nat.Prime 22651 := prime_of_valid (c := cert_22651) (by decide)
theorem prime_22669 : Nat.Prime 22669 := prime_of_valid (c := cert_22669) (by decide)
theorem prime_22679 : Nat.Prime 22679 := prime_of_valid (c := cert_22679) (by decide)
theorem prime_22691 : Nat.Prime 22691 := prime_of_valid (c := cert_22691) (by decide)
theorem prime_22697 : Nat.Prime 22697 := prime_of_valid (c := cert_22697) (by decide)
theorem prime_22699 : Nat.Prime 22699 := prime_of_valid (c := cert_22699) (by decide)
theorem prime_22709 : Nat.Prime 22709 := prime_of_valid (c := cert_22709) (by decide)
theorem prime_22717 : Nat.Prime 22717 := prime_of_valid (c := cert_22717) (by decide)
theorem prime_22721 : Nat.Prime 22721 := prime_of_valid (c := cert_22721) (by decide)
theorem prime_22727 : Nat.Prime 22727 := prime_of_valid (c := cert_22727) (by decide)
theorem prime_22739 : Nat.Prime 22739 := prime_of_valid (c := cert_22739) (by decide)
theorem prime_22741 : Nat.Prime 22741 := prime_of_valid (c := cert_22741) (by decide)
theorem prime_22751 : Nat.Prime 22751 := prime_of_valid (c := cert_22751) (by decide)
theorem prime_22769 : Nat.Prime 22769 := prime_of_valid (c := cert_22769) (by decide)
theorem prime_22777 : Nat.Prime 22777 := prime_of_valid (c := cert_22777) (by decide)
theorem prime_22783 : Nat.Prime 22783 := prime_of_valid (c := cert_22783) (by decide)
theorem prime_22787 : Nat.Prime 22787 := prime_of_valid (c := cert_22787) (by decide)
theorem prime_22807 : Nat.Prime 22807 := prime_of_valid (c := cert_22807) (by decide)
theorem prime_22811 : Nat.Prime 22811 := prime_of_valid (c := cert_22811) (by decide)
theorem prime_22817 : Nat.Prime 22817 := prime_of_valid (c := cert_22817) (by decide)
theorem prime_22853 : Nat.Prime 22853 := prime_of_valid (c := cert_22853) (by decide)
theorem prime_22859 : Nat.Prime 22859 := prime_of_valid (c := cert_22859) (by decide)
theorem prime_22861 : Nat.Prime 22861 := prime_of_valid (c := cert_22861) (by decide)
theorem prime_22871 : Nat.Prime 22871 := prime_of_valid (c := cert_22871) (by decide)
theorem prime_22877 : Nat.Prime 22877 := prime_of_valid (c := cert_22877) (by decide)
theorem prime_22901 : Nat.Prime 22901 := prime_of_valid (c := cert_22901) (by decide)
theorem prime_22907 : Nat.Prime 22907 := prime_of_valid (c := cert_22907) (by decide)
theorem prime_22921 : Nat.Prime 22921 := prime_of_valid (c := cert_22921) (by decide)
theorem prime_22937 : Nat.Prime 22937 := prime_of_valid (c := cert_22937) (by decide)
theorem prime_22943 : Nat.Prime 22943 := prime_of_valid (c := cert_22943) (by decide)
theorem prime_22961 : Nat.Prime 22961 := prime_of_valid (c := cert_22961) (by decide)
theorem prime_22963 : Nat.Prime 22963 := prime_of_valid (c := cert_22963) (by decide)
theorem prime_22973 : Nat.Prime 22973 := prime_of_valid (c := cert_22973) (by decide)
theorem prime_22993 : Nat.Prime 22993 := prime_of_valid (c := cert_22993) (by decide)
theorem prime_23003 : Nat.Prime 23003 := prime_of_valid (c := cert_23003) (by decide)
theorem prime_23011 : Nat.Prime 23011 := prime_of_valid (c := cert_23011) (by decide)
theorem prime_23017 : Nat.Prime 23017 := prime_of_valid (c := cert_23017) (by decide)
theorem prime_23021 : Nat.Prime 23021 := prime_of_valid (c := cert_23021) (by decide)
theorem prime_23027 : Nat.Prime 23027 := prime_of_valid (c := cert_23027) (by decide)
theorem prime_23029 : Nat.Prime 23029 := prime_of_valid (c := cert_23029) (by decide)
theorem prime_23039 : Nat.Prime 23039 := prime_of_valid (c := cert_23039) (by decide)
theorem prime_23041 : Nat.Prime 23041 := prime_of_valid (c := cert_23041) (by decide)
theorem prime_23053 : Nat.Prime 23053 := prime_of_valid (c := cert_23053) (by decide)
theorem prime_23057 : Nat.Prime 23057 := prime_of_valid (c := cert_23057) (by decide)
theorem prime_23059 : Nat.Prime 23059 := prime_of_valid (c := cert_23059) (by decide)
theorem prime_23063 : Nat.Prime 23063 := prime_of_valid (c := cert_23063) (by decide)
theorem prime_23071 : Nat.Prime 23071 := prime_of_valid (c := cert_23071) (by decide)
theorem prime_23081 : Nat.Prime 23081 := prime_of_valid (c := cert_23081) (by decide)
theorem prime_23087 : Nat.Prime 23087 := prime_of_valid (c := cert_23087) (by decide)
theorem prime_23099 : Nat.Prime 23099 := prime_of_valid (c := cert_23099) (by decide)
theorem prime_23117 : Nat.Prime 23117 := prime_of_valid (c := cert_23117) (by decide)
theorem prime_23131 : Nat.Prime 23131 := prime_of_valid (c := cert_23131) (by decide)
theorem prime_23143 : Nat.Prime 23143 := prime_of_valid (c := cert_23143) (by decide)
theorem prime_23159 : Nat.Prime 23159 := prime_of_valid (c := cert_23159) (by decide)
theorem prime_23167 : Nat.Prime 23167 := prime_of_valid (c := cert_23167) (by decide)
theorem prime_23173 : Nat.Prime 23173 := prime_of_valid (c := cert_23173) (by decide)
theorem prime_23189 : Nat.Prime 23189 := prime_of_valid (c := cert_23189) (by decide)
theorem prime_23197 : Nat.Prime 23197 := prime_of_valid (c := cert_23197) (by decide)
theorem prime_23201 : Nat.Prime 23201 := prime_of_valid (c := cert_23201) (by decide)
theorem prime_23203 : Nat.Prime 23203 := prime_of_valid (c := cert_23203) (by decide)
theorem prime_23209 : Nat.Prime 23209 := prime_of_valid (c := cert_23209) (by decide)
theorem prime_23227 : Nat.Prime 23227 := prime_of_valid (c := cert_23227) (by decide)
theorem prime_23251 : Nat.Prime 23251 := prime_of_valid (c := cert_23251) (by decide)
theorem prime_23269 : Nat.Prime 23269 := prime_of_valid (c := cert_23269) (by decide)
theorem prime_23279 : Nat.Prime 23279 := prime_of_valid (c := cert_23279) (by decide)
theorem prime_23291 : Nat.Prime 23291 := prime_of_valid (c := cert_23291) (by decide)
theorem prime_23293 : Nat.Prime 23293 := prime_of_valid (c := cert_23293) (by decide)
theorem prime_23297 : Nat.Prime 23297 := prime_of_valid (c := cert_23297) (by decide)
theorem prime_23311 : Nat.Prime 23311 := prime_of_valid (c := cert_23311) (by decide)
theorem prime_23321 : Nat.Prime 23321 := prime_of_valid (c := cert_23321) (by decide)
theorem prime_23327 : Nat.Prime 23327 := prime_of_valid (c := cert_23327) (by decide)
theorem prime_23333 : Nat.Prime 23333 := prime_of_valid (c := cert_23333) (by decide)
theorem prime_23339 : Nat.Prime 23339 := prime_of_valid (c := cert_23339) (by decide)
theorem prime_23357 : Nat.Prime 23357 := prime_of_valid (c := cert_23357) (by decide)
theorem prime_23369 : Nat.Prime 23369 := prime_of_valid (c := cert_23369) (by decide)
theorem prime_23399 : Nat.Prime 23399 := prime_of_valid (c := cert_23399) (by decide)
theorem prime_23417 : Nat.Prime 23417 := prime_of_valid (c := cert_23417) (by decide)
theorem prime_23431 : Nat.Prime 23431 := prime_of_valid (c := cert_23431) (by decide)
theorem prime_23447 : Nat.Prime 23447 := prime_of_valid (c := cert_23447) (by decide)
theorem prime_23459 : Nat.Prime 23459 := prime_of_valid (c := cert_23459) (by decide)
theorem prime_23473 : Nat.Prime 23473 := prime_of_valid (c := cert_23473) (by decide)
theorem prime_23497 : Nat.Prime 23497 := prime_of_valid (c := cert_23497) (by decide)
theorem prime_23509 : Nat.Prime 23509 := prime_of_valid (c := cert_23509) (by decide)
theorem prime_23531 : Nat.Prime 23531 := prime_of_valid (c := cert_23531) (by decide)
theorem prime_23537 : Nat.Prime 23537 := prime_of_valid (c := cert_23537) (by decide)
theorem prime_23539 : Nat.Prime 23539 := prime_of_valid (c := cert_23539) (by decide)
theorem prime_23549 : Nat.Prime 23549 := prime_of_valid (c := cert_23549) (by decide)
theorem prime_23557 : Nat.Prime 23557 := prime_of_valid (c := cert_23557) (by decide)
theorem prime_23561 : Nat.Prime 23561 := prime_of_valid (c := cert_23561) (by decide)
theorem prime_23563 : Nat.Prime 23563 := prime_of_valid (c := cert_23563) (by decide)
theorem prime_23567 : Nat.Prime 23567 := prime_of_valid (c := cert_23567) (by decide)
theorem prime_23581 : Nat.Prime 23581 := prime_of_valid (c := cert_23581) (by decide)
theorem prime_23593 : Nat.Prime 23593 := prime_of_valid (c := cert_23593) (by decide)
theorem prime_23599 : Nat.Prime 23599 := prime_of_valid (c := cert_23599) (by decide)
theorem prime_23603 : Nat.Prime 23603 := prime_of_valid (c := cert_23603) (by decide)
theorem prime_23609 : Nat.Prime 23609 := prime_of_valid (c := cert_23609) (by decide)
theorem prime_23623 : Nat.Prime 23623 := prime_of_valid (c := cert_23623) (by decide)
theorem prime_23627 : Nat.Prime 23627 := prime_of_valid (c := cert_23627) (by decide)
theorem prime_23629 : Nat.Prime 23629 := prime_of_valid (c := cert_23629) (by decide)
theorem prime_23633 : Nat.Prime 23633 := prime_of_valid (c := cert_23633) (by decide)
theorem prime_23663 : Nat.Prime 23663 := prime_of_valid (c := cert_23663) (by decide)
theorem prime_23669 : Nat.Prime 23669 := prime_of_valid (c := cert_23669) (by decide)
theorem prime_23671 : Nat.Prime 23671 := prime_of_valid (c := cert_23671) (by decide)
theorem prime_23677 : Nat.Prime 23677 := prime_of_valid (c := cert_23677) (by decide)
theorem prime_23687 : Nat.Prime 23687 := prime_of_valid (c := cert_23687) (by decide)
theorem prime_23689 : Nat.Prime 23689 := prime_of_valid (c := cert_23689) (by decide)
theorem prime_23719 : Nat.Prime 23719 := prime_of_valid (c := cert_23719) (by decide)
theorem prime_23741 : Nat.Prime 23741 := prime_of_valid (c := cert_23741) (by decide)
theorem prime_23743 : Nat.Prime 23743 := prime_of_valid (c := cert_23743) (by decide)
theorem prime_23747 : Nat.Prime 23747 := prime_of_valid (c := cert_23747) (by decide)
theorem prime_23753 : Nat.Prime 23753 := prime_of_valid (c := cert_23753) (by decide)
theorem prime_23761 : Nat.Prime 23761 := prime_of_valid (c := cert_23761) (by decide)
theorem prime_23767 : Nat.Prime 23767 := prime_of_valid (c := cert_23767) (by decide)
theorem prime_23773 : Nat.Prime 23773 := prime_of_valid (c := cert_23773) (by decide)
theorem prime_23789 : Nat.Prime 23789 := prime_of_valid (c := cert_23789) (by decide)
theorem prime_23801 : Nat.Prime 23801 := prime_of_valid (c := cert_23801) (by decide)
theorem prime_23813 : Nat.Prime 23813 := prime_of_valid (c := cert_23813) (by decide)
theorem prime_23819 : Nat.Prime 23819 := prime_of_valid (c := cert_23819) (by decide)
theorem prime_23827 : Nat.Prime 23827 := prime_of_valid (c := cert_23827) (by decide)
theorem prime_23831 : Nat.Prime 23831 := prime_of_valid (c := cert_23831) (by decide)
theorem prime_23833 : Nat.Prime 23833 := prime_of_valid (c := cert_23833) (by decide)
theorem prime_23857 : Nat.Prime 23857 := prime_of_valid (c := cert_23857) (by decide)
theorem prime_23869 : Nat.Prime 23869 := prime_of_valid (c := cert_23869) (by decide)
theorem prime_23873 : Nat.Prime 23873 := prime_of_valid (c := cert_23873) (by decide)
theorem prime_23887 : Nat.Prime 23887 := prime_of_valid (c := cert_23887) (by decide)
theorem prime_23893 : Nat.Prime 23893 := prime_of_valid (c := cert_23893) (by decide)
theorem prime_23899 : Nat.Prime 23899 := prime_of_valid (c := cert_23899) (by decide)
theorem prime_23909 : Nat.Prime 23909 := prime_of_valid (c := cert_23909) (by decide)
theorem prime_23911 : Nat.Prime 23911 := prime_of_valid (c := cert_23911) (by decide)
theorem prime_23917 : Nat.Prime 23917 := prime_of_valid (c := cert_23917) (by decide)
theorem prime_23929 : Nat.Prime 23929 := prime_of_valid (c := cert_23929) (by decide)
theorem prime_23957 : Nat.Prime 23957 := prime_of_valid (c := cert_23957) (by decide)
theorem prime_23971 : Nat.Prime 23971 := prime_of_valid (c := cert_23971) (by decide)
theorem prime_23977 : Nat.Prime 23977 := prime_of_valid (c := cert_23977) (by decide)
theorem prime_23981 : Nat.Prime 23981 := prime_of_valid (c := cert_23981) (by decide)
theorem prime_23993 : Nat.Prime 23993 := prime_of_valid (c := cert_23993) (by decide)
theorem prime_24001 : Nat.Prime 24001 := prime_of_valid (c := cert_24001) (by decide)
theorem prime_24007 : Nat.Prime 24007 := prime_of_valid (c := cert_24007) (by decide)
theorem prime_24019 : Nat.Prime 24019 := prime_of_valid (c := cert_24019) (by decide)
theorem prime_24023 : Nat.Prime 24023 := prime_of_valid (c := cert_24023) (by decide)
theorem prime_24029 : Nat.Prime 24029 := prime_of_valid (c := cert_24029) (by decide)
theorem prime_24043 : Nat.Prime 24043 := prime_of_valid (c := cert_24043) (by decide)
theorem prime_24049 : Nat.Prime 24049 := prime_of_valid (c := cert_24049) (by decide)
theorem prime_24061 : Nat.Prime 24061 := prime_of_valid (c := cert_24061) (by decide)
theorem prime_24071 : Nat.Prime 24071 := prime_of_valid (c := cert_24071) (by decide)
theorem prime_24077 : Nat.Prime 24077 := prime_of_valid (c := cert_24077) (by decide)
theorem prime_24083 : Nat.Prime 24083 := prime_of_valid (c := cert_24083) (by decide)
theorem prime_24091 : Nat.Prime 24091 := prime_of_valid (c := cert_24091) (by decide)
theorem prime_24097 : Nat.Prime 24097 := prime_of_valid (c := cert_24097) (by decide)
theorem prime_24103 : Nat.Prime 24103 := prime_of_valid (c := cert_24103) (by decide)
theorem prime_24109 : Nat.Prime 24109 := prime_of_valid (c := cert_24109) (by decide)
theorem prime_24113 : Nat.Prime 24113 := prime_of_valid (c := cert_24113) (by decide)
theorem prime_24121 : Nat.Prime 24121 := prime_of_valid (c := cert_24121) (by decide)
theorem prime_24133 : Nat.Prime 24133 := prime_of_valid (c := cert_24133) (by decide)
theorem prime_24137 : Nat.Prime 24137 := prime_of_valid (c := cert_24137) (by decide)
theorem prime_24151 : Nat.Prime 24151 := prime_of_valid (c := cert_24151) (by decide)
theorem prime_24169 : Nat.Prime 24169 := prime_of_valid (c := cert_24169) (by decide)
theorem prime_24179 : Nat.Prime 24179 := prime_of_valid (c := cert_24179) (by decide)
theorem prime_24181 : Nat.Prime 24181 := prime_of_valid (c := cert_24181) (by decide)
theorem prime_24197 : Nat.Prime 24197 := prime_of_valid (c := cert_24197) (by decide)
theorem prime_24203 : Nat.Prime 24203 := prime_of_valid (c := cert_24203) (by decide)
theorem prime_24223 : Nat.Prime 24223 := prime_of_valid (c := cert_24223) (by decide)
theorem prime_24229 : Nat.Prime 24229 := prime_of_valid (c := cert_24229) (by decide)
theorem prime_24239 : Nat.Prime 24239 := prime_of_valid (c := cert_24239) (by decide)
theorem prime_24247 : Nat.Prime 24247 := prime_of_valid (c := cert_24247) (by decide)
theorem prime_24251 : Nat.Prime 24251 := prime_of_valid (c := cert_24251) (by decide)
theorem prime_24281 : Nat.Prime 24281 := prime_of_valid (c := cert_24281) (by decide)
theorem prime_24317 : Nat.Prime 24317 := prime_of_valid (c := cert_24317) (by decide)
theorem prime_24329 : Nat.Prime 24329 := prime_of_valid (c := cert_24329) (by decide)
theorem prime_24337 : Nat.Prime 24337 := prime_of_valid (c := cert_24337) (by decide)
theorem prime_24359 : Nat.Prime 24359 := prime_of_valid (c := cert_24359) (by decide)
theorem prime_24371 : Nat.Prime 24371 := prime_of_valid (c := cert_24371) (by decide)
theorem prime_24373 : Nat.Prime 24373 := prime_of_valid (c := cert_24373) (by decide)
theorem prime_24379 : Nat.Prime 24379 := prime_of_valid (c := cert_24379) (by decide)
theorem prime_24391 : Nat.Prime 24391 := prime_of_valid (c := cert_24391) (by decide)
theorem prime_24407 : Nat.Prime 24407 := prime_of_valid (c := cert_24407) (by decide)
theorem prime_24413 : Nat.Prime 24413 := prime_of_valid (c := cert_24413) (by decide)
theorem prime_24419 : Nat.Prime 24419 := prime_of_valid (c := cert_24419) (by decide)
theorem prime_24421 : Nat.Prime 24421 := prime_of_valid (c := cert_24421) (by decide)
theorem prime_24439 : Nat.Prime 24439 := prime_of_valid (c := cert_24439) (by decide)
theorem prime_24443 : Nat.Prime 24443 := prime_of_valid (c := cert_24443) (by decide)
theorem prime_24469 : Nat.Prime 24469 := prime_of_valid (c := cert_24469) (by decide)
theorem prime_24473 : Nat.Prime 24473 := prime_of_valid (c := cert_24473) (by decide)
theorem prime_24481 : Nat.Prime 24481 := prime_of_valid (c := cert_24481) (by decide)
theorem prime_24499 : Nat.Prime 24499 := prime_of_valid (c := cert_24499) (by decide)
theorem prime_24509 : Nat.Prime 24509 := prime_of_valid (c := cert_24509) (by decide)
theorem prime_24517 : Nat.Prime 24517 := prime_of_valid (c := cert_24517) (by decide)
theorem prime_24527 : Nat.Prime 24527 := prime_of_valid (c := cert_24527) (by decide)
theorem prime_24533 : Nat.Prime 24533 := prime_of_valid (c := cert_24533) (by decide)
theorem prime_24547 : Nat.Prime 24547 := prime_of_valid (c := cert_24547) (by decide)
theorem prime_24551 : Nat.Prime 24551 := prime_of_valid (c := cert_24551) (by decide)
theorem prime_24571 : Nat.Prime 24571 := prime_of_valid (c := cert_24571) (by decide)
theorem prime_24611 : Nat.Prime 24611 := prime_of_valid (c := cert_24611) (by decide)
theorem prime_24623 : Nat.Prime 24623 := prime_of_valid (c := cert_24623) (by decide)
theorem prime_24631 : Nat.Prime 24631 := prime_of_valid (c := cert_24631) (by decide)
theorem prime_24659 : Nat.Prime 24659 := prime_of_valid (c := cert_24659) (by decide)
theorem prime_24671 : Nat.Prime 24671 := prime_of_valid (c := cert_24671) (by decide)
theorem prime_24677 : Nat.Prime 24677 := prime_of_valid (c := cert_24677) (by decide)
theorem prime_24683 : Nat.Prime 24683 := prime_of_valid (c := cert_24683) (by decide)
theorem prime_24691 : Nat.Prime 24691 := prime_of_valid (c := cert_24691) (by decide)
theorem prime_24697 : Nat.Prime 24697 := prime_of_valid (c := cert_24697) (by decide)
theorem prime_24709 : Nat.Prime 24709 := prime_of_valid (c := cert_24709) (by decide)
theorem prime_24733 : Nat.Prime 24733 := prime_of_valid (c := cert_24733) (by decide)
theorem prime_24749 : Nat.Prime 24749 := prime_of_valid (c := cert_24749) (by decide)
theorem prime_24763 : Nat.Prime 24763 := prime_of_valid (c := cert_24763) (by decide)
theorem prime_24767 : Nat.Prime 24767 := prime_of_valid (c := cert_24767) (by decide)
theorem prime_24781 : Nat.Prime 24781 := prime_of_valid (c := cert_24781) (by decide)
theorem prime_24793 : Nat.Prime 24793 := prime_of_valid (c := cert_24793) (by decide)
theorem prime_24799 : Nat.Prime 24799 := prime_of_valid (c := cert_24799) (by decide)
theorem prime_24809 : Nat.Prime 24809 := prime_of_valid (c := cert_24809) (by decide)
theorem prime_24821 : Nat.Prime 24821 := prime_of_valid (c := cert_24821) (by decide)
theorem prime_24841 : Nat.Prime 24841 := prime_of_valid (c := cert_24841) (by decide)
theorem prime_24847 : Nat.Prime 24847 := prime_of_valid (c := cert_24847) (by decide)
theorem prime_24851 : Nat.Prime 24851 := prime_of_valid (c := cert_24851) (by decide)
theorem prime_24859 : Nat.Prime 24859 := prime_of_valid (c := cert_24859) (by decide)
theorem prime_24877 : Nat.Prime 24877 := prime_of_valid (c := cert_24877) (by decide)
theorem prime_24889 : Nat.Prime 24889 := prime_of_valid (c := cert_24889) (by decide)
theorem prime_24907 : Nat.Prime 24907 := prime_of_valid (c := cert_24907) (by decide)
theorem prime_24917 : Nat.Prime 24917 := prime_of_valid (c := cert_24917) (by decide)
theorem prime_24919 : Nat.Prime 24919 := prime_of_valid (c := cert_24919) (by decide)
theorem prime_24923 : Nat.Prime 24923 := prime_of_valid (c := cert_24923) (by decide)
theorem prime_24943 : Nat.Prime 24943 := prime_of_valid (c := cert_24943) (by decide)
theorem prime_24953 : Nat.Prime 24953 := prime_of_valid (c := cert_24953) (by decide)
theorem prime_24967 : Nat.Prime 24967 := prime_of_valid (c := cert_24967) (by decide)
theorem prime_24971 : Nat.Prime 24971 := prime_of_valid (c := cert_24971) (by decide)
theorem prime_24977 : Nat.Prime 24977 := prime_of_valid (c := cert_24977) (by decide)
theorem prime_24989 : Nat.Prime 24989 := prime_of_valid (c := cert_24989) (by decide)
theorem prime_25013 : Nat.Prime 25013 := prime_of_valid (c := cert_25013) (by decide)
theorem prime_25031 : Nat.Prime 25031 := prime_of_valid (c := cert_25031) (by decide)
theorem prime_25033 : Nat.Prime 25033 := prime_of_valid (c := cert_25033) (by decide)
theorem prime_25037 : Nat.Prime 25037 := prime_of_valid (c := cert_25037) (by decide)
theorem prime_25057 : Nat.Prime 25057 := prime_of_valid (c := cert_25057) (by decide)
theorem prime_25073 : Nat.Prime 25073 := prime_of_valid (c := cert_25073) (by decide)
theorem prime_25087 : Nat.Prime 25087 := prime_of_valid (c := cert_25087) (by decide)
theorem prime_25097 : Nat.Prime 25097 := prime_of_valid (c := cert_25097) (by decide)
theorem prime_25111 : Nat.Prime 25111 := prime_of_valid (c := cert_25111) (by decide)
theorem prime_25117 : Nat.Prime 25117 := prime_of_valid (c := cert_25117) (by decide)
theorem prime_25121 : Nat.Prime 25121 := prime_of_valid (c := cert_25121) (by decide)
theorem prime_25127 : Nat.Prime 25127 := prime_of_valid (c := cert_25127) (by decide)
theorem prime_25147 : Nat.Prime 25147 := prime_of_valid (c := cert_25147) (by decide)
theorem prime_25153 : Nat.Prime 25153 := prime_of_valid (c := cert_25153) (by decide)
theorem prime_25163 : Nat.Prime 25163 := prime_of_valid (c := cert_25163) (by decide)
theorem prime_25169 : Nat.Prime 25169 := prime_of_valid (c := cert_25169) (by decide)
theorem prime_25171 : Nat.Prime 25171 := prime_of_valid (c := cert_25171) (by decide)
theorem prime_25183 : Nat.Prime 25183 := prime_of_valid (c := cert_25183) (by decide)
theorem prime_25189 : Nat.Prime 25189 := prime_of_valid (c := cert_25189) (by decide)
theorem prime_25219 : Nat.Prime 25219 := prime_of_valid (c := cert_25219) (by decide)
theorem prime_25229 : Nat.Prime 25229 := prime_of_valid (c := cert_25229) (by decide)
theorem prime_25237 : Nat.Prime 25237 := prime_of_valid (c := cert_25237) (by decide)
theorem prime_25243 : Nat.Prime 25243 := prime_of_valid (c := cert_25243) (by decide)
theorem prime_25247 : Nat.Prime 25247 := prime_of_valid (c := cert_25247) (by decide)
theorem prime_25253 : Nat.Prime 25253 := prime_of_valid (c := cert_25253) (by decide)
theorem prime_25261 : Nat.Prime 25261 := prime_of_valid (c := cert_25261) (by decide)
theorem prime_25301 : Nat.Prime 25301 := prime_of_valid (c := cert_25301) (by decide)
theorem prime_25303 : Nat.Prime 25303 := prime_of_valid (c := cert_25303) (by decide)
theorem prime_25307 : Nat.Prime 25307 := prime_of_valid (c := cert_25307) (by decide)
theorem prime_25309 : Nat.Prime 25309 := prime_of_valid (c := cert_25309) (by decide)
theorem prime_25321 : Nat.Prime 25321 := prime_of_valid (c := cert_25321) (by decide)
theorem prime_25343 : Nat.Prime 25343 := prime_of_valid (c := cert_25343) (by decide)
theorem prime_25349 : Nat.Prime 25349 := prime_of_valid (c := cert_25349) (by decide)
theorem prime_25357 : Nat.Prime 25357 := prime_of_valid (c := cert_25357) (by decide)
theorem prime_25367 : Nat.Prime 25367 := prime_of_valid (c := cert_25367) (by decide)
theorem prime_25373 : Nat.Prime 25373 := prime_of_valid (c := cert_25373) (by decide)
theorem prime_25391 : Nat.Prime 25391 := prime_of_valid (c := cert_25391) (by decide)
theorem prime_25409 : Nat.Prime 25409 := prime_of_valid (c := cert_25409) (by decide)
theorem prime_25411 : Nat.Prime 25411 := prime_of_valid (c := cert_25411) (by decide)
theorem prime_25423 : Nat.Prime 25423 := prime_of_valid (c := cert_25423) (by decide)
theorem prime_25439 : Nat.Prime 25439 := prime_of_valid (c := cert_25439) (by decide)
theorem prime_25447 : Nat.Prime 25447 := prime_of_valid (c := cert_25447) (by decide)
theorem prime_25453 : Nat.Prime 25453 := prime_of_valid (c := cert_25453) (by decide)
theorem prime_25457 : Nat.Prime 25457 := prime_of_valid (c := cert_25457) (by decide)
theorem prime_25463 : Nat.Prime 25463 := prime_of_valid (c := cert_25463) (by decide)
theorem prime_25469 : Nat.Prime 25469 := prime_of_valid (c := cert_25469) (by decide)
theorem prime_25471 : Nat.Prime 25471 := prime_of_valid (c := cert_25471) (by decide)
theorem prime_25523 : Nat.Prime 25523 := prime_of_valid (c := cert_25523) (by decide)
theorem prime_25537 : Nat.Prime 25537 := prime_of_valid (c := cert_25537) (by decide)
theorem prime_25541 : Nat.Prime 25541 := prime_of_valid (c := cert_25541) (by decide)
theorem prime_25561 : Nat.Prime 25561 := prime_of_valid (c := cert_25561) (by decide)
theorem prime_25577 : Nat.Prime 25577 := prime_of_valid (c := cert_25577) (by decide)
theorem prime_25579 : Nat.Prime 25579 := prime_of_valid (c := cert_25579) (by decide)
theorem prime_25583 : Nat.Prime 25583 := prime_of_valid (c := cert_25583) (by decide)
theorem prime_25589 : Nat.Prime 25589 := prime_of_valid (c := cert_25589) (by decide)
theorem prime_25601 : Nat.Prime 25601 := prime_of_valid (c := cert_25601) (by decide)
theorem prime_25603 : Nat.Prime 25603 := prime_of_valid (c := cert_25603) (by decide)
theorem prime_25609 : Nat.Prime 25609 := prime_of_valid (c := cert_25609) (by decide)
theorem prime_25621 : Nat.Prime 25621 := prime_of_valid (c := cert_25621) (by decide)
theorem prime_25633 : Nat.Prime 25633 := prime_of_valid (c := cert_25633) (by decide)
theorem prime_25639 : Nat.Prime 25639 := prime_of_valid (c := cert_25639) (by decide)
theorem prime_25643 : Nat.Prime 25643 := prime_of_valid (c := cert_25643) (by decide)
theorem prime_25657 : Nat.Prime 25657 := prime_of_valid (c := cert_25657) (by decide)
theorem prime_25673 : Nat.Prime 25673 := prime_of_valid (c := cert_25673) (by decide)
theorem prime_25679 : Nat.Prime 25679 := prime_of_valid (c := cert_25679) (by decide)
theorem prime_25693 : Nat.Prime 25693 := prime_of_valid (c := cert_25693) (by decide)
theorem prime_25703 : Nat.Prime 25703 := prime_of_valid (c := cert_25703) (by decide)
theorem prime_25717 : Nat.Prime 25717 := prime_of_valid (c := cert_25717) (by decide)
theorem prime_25733 : Nat.Prime 25733 := prime_of_valid (c := cert_25733) (by decide)
theorem prime_25741 : Nat.Prime 25741 := prime_of_valid (c := cert_25741) (by decide)
theorem prime_25747 : Nat.Prime 25747 := prime_of_valid (c := cert_25747) (by decide)
theorem prime_25759 : Nat.Prime 25759 := prime_of_valid (c := cert_25759) (by decide)
theorem prime_25763 : Nat.Prime 25763 := prime_of_valid (c := cert_25763) (by decide)
theorem prime_25771 : Nat.Prime 25771 := prime_of_valid (c := cert_25771) (by decide)
theorem prime_25793 : Nat.Prime 25793 := prime_of_valid (c := cert_25793) (by decide)
theorem prime_25799 : Nat.Prime 25799 := prime_of_valid (c := cert_25799) (by decide)
theorem prime_25801 : Nat.Prime 25801 := prime_of_valid (c := cert_25801) (by decide)
theorem prime_25819 : Nat.Prime 25819 := prime_of_valid (c := cert_25819) (by decide)
theorem prime_25841 : Nat.Prime 25841 := prime_of_valid (c := cert_25841) (by decide)
theorem prime_25847 : Nat.Prime 25847 := prime_of_valid (c := cert_25847) (by decide)
theorem prime_25849 : Nat.Prime 25849 := prime_of_valid (c := cert_25849) (by decide)
theorem prime_25867 : Nat.Prime 25867 := prime_of_valid (c := cert_25867) (by decide)
theorem prime_25873 : Nat.Prime 25873 := prime_of_valid (c := cert_25873) (by decide)
theorem prime_25889 : Nat.Prime 25889 := prime_of_valid (c := cert_25889) (by decide)
theorem prime_25903 : Nat.Prime 25903 := prime_of_valid (c := cert_25903) (by decide)
theorem prime_25913 : Nat.Prime 25913 := prime_of_valid (c := cert_25913) (by decide)
theorem prime_25919 : Nat.Prime 25919 := prime_of_valid (c := cert_25919) (by decide)
theorem prime_25931 : Nat.Prime 25931 := prime_of_valid (c := cert_25931) (by decide)
theorem prime_25933 : Nat.Prime 25933 := prime_of_valid (c := cert_25933) (by decide)
theorem prime_25939 : Nat.Prime 25939 := prime_of_valid (c := cert_25939) (by decide)
theorem prime_25943 : Nat.Prime 25943 := prime_of_valid (c := cert_25943) (by decide)
theorem prime_25951 : Nat.Prime 25951 := prime_of_valid (c := cert_25951) (by decide)
theorem prime_25981 : Nat.Prime 25981 := prime_of_valid (c := cert_25981) (by decide)
theorem prime_25999 : Nat.Prime 25999 := prime_of_valid (c := cert_25999) (by decide)
theorem prime_26003 : Nat.Prime 26003 := prime_of_valid (c := cert_26003) (by decide)
theorem prime_26017 : Nat.Prime 26017 := prime_of_valid (c := cert_26017) (by decide)
theorem prime_26021 : Nat.Prime 26021 := prime_of_valid (c := cert_26021) (by decide)
theorem prime_26029 : Nat.Prime 26029 := prime_of_valid (c := cert_26029) (by decide)
theorem prime_26041 : Nat.Prime 26041 := prime_of_valid (c := cert_26041) (by decide)
theorem prime_26053 : Nat.Prime 26053 := prime_of_valid (c := cert_26053) (by decide)
theorem prime_26083 : Nat.Prime 26083 := prime_of_valid (c := cert_26083) (by decide)
theorem prime_26099 : Nat.Prime 26099 := prime_of_valid (c := cert_26099) (by decide)
theorem prime_26107 : Nat.Prime 26107 := prime_of_valid (c := cert_26107) (by decide)
theorem prime_26111 : Nat.Prime 26111 := prime_of_valid (c := cert_26111) (by decide)
theorem prime_26113 : Nat.Prime 26113 := prime_of_valid (c := cert_26113) (by decide)
theorem prime_26119 : Nat.Prime 26119 := prime_of_valid (c := cert_26119) (by decide)
theorem prime_26141 : Nat.Prime 26141 := prime_of_valid (c := cert_26141) (by decide)
theorem prime_26153 : Nat.Prime 26153 := prime_of_valid (c := cert_26153) (by decide)
theorem prime_26161 : Nat.Prime 26161 := prime_of_valid (c := cert_26161) (by decide)
theorem prime_26171 : Nat.Prime 26171 := prime_of_valid (c := cert_26171) (by decide)
theorem prime_26177 : Nat.Prime 26177 := prime_of_valid (c := cert_26177) (by decide)
theorem prime_26183 : Nat.Prime 26183 := prime_of_valid (c := cert_26183) (by decide)
theorem prime_26189 : Nat.Prime 26189 := prime_of_valid (c := cert_26189) (by decide)
theorem prime_26203 : Nat.Prime 26203 := prime_of_valid (c := cert_26203) (by decide)
theorem prime_26209 : Nat.Prime 26209 := prime_of_valid (c := cert_26209) (by decide)
theorem prime_26227 : Nat.Prime 26227 := prime_of_valid (c := cert_26227) (by decide)
theorem prime_26237 : Nat.Prime 26237 := prime_of_valid (c := cert_26237) (by decide)
theorem prime_26249 : Nat.Prime 26249 := prime_of_valid (c := cert_26249) (by decide)
theorem prime_26251 : Nat.Prime 26251 := prime_of_valid (c := cert_26251) (by decide)
theorem prime_26261 : Nat.Prime 26261 := prime_of_valid (c := cert_26261) (by decide)
theorem prime_26263 : Nat.Prime 26263 := prime_of_valid (c := cert_26263) (by decide)
theorem prime_26267 : Nat.Prime 26267 := prime_of_valid (c := cert_26267) (by decide)
theorem prime_26293 : Nat.Prime 26293 := prime_of_valid (c := cert_26293) (by decide)
theorem prime_26297 : Nat.Prime 26297 := prime_of_valid (c := cert_26297) (by decide)
theorem prime_26309 : Nat.Prime 26309 := prime_of_valid (c := cert_26309) (by decide)
theorem prime_26317 : Nat.Prime 26317 := prime_of_valid (c := cert_26317) (by decide)
theorem prime_26321 : Nat.Prime 26321 := prime_of_valid (c := cert_26321) (by decide)
theorem prime_26339 : Nat.Prime 26339 := prime_of_valid (c := cert_26339) (by decide)
theorem prime_26347 : Nat.Prime 26347 := prime_of_valid (c := cert_26347) (by decide)
theorem prime_26357 : Nat.Prime 26357 := prime_of_valid (c := cert_26357) (by decide)
theorem prime_26371 : Nat.Prime 26371 := prime_of_valid (c := cert_26371) (by decide)
theorem prime_26387 : Nat.Prime 26387 := prime_of_valid (c := cert_26387) (by decide)
theorem prime_26393 : Nat.Prime 26393 := prime_of_valid (c := cert_26393) (by decide)
theorem prime_26399 : Nat.Prime 26399 := prime_of_valid (c := cert_26399) (by decide)
theorem prime_26407 : Nat.Prime 26407 := prime_of_valid (c := cert_26407) (by decide)
theorem prime_26417 : Nat.Prime 26417 := prime_of_valid (c := cert_26417) (by decide)
theorem prime_26423 : Nat.Prime 26423 := prime_of_valid (c := cert_26423) (by decide)
theorem prime_26431 : Nat.Prime 26431 := prime_of_valid (c := cert_26431) (by decide)
theorem prime_26437 : Nat.Prime 26437 := prime_of_valid (c := cert_26437) (by decide)
theorem prime_26449 : Nat.Prime 26449 := prime_of_valid (c := cert_26449) (by decide)
theorem prime_26459 : Nat.Prime 26459 := prime_of_valid (c := cert_26459) (by decide)
theorem prime_26479 : Nat.Prime 26479 := prime_of_valid (c := cert_26479) (by decide)
theorem prime_26489 : Nat.Prime 26489 := prime_of_valid (c := cert_26489) (by decide)
theorem prime_26501 : Nat.Prime 26501 := prime_of_valid (c := cert_26501) (by decide)
theorem prime_26513 : Nat.Prime 26513 := prime_of_valid (c := cert_26513) (by decide)
theorem prime_26539 : Nat.Prime 26539 := prime_of_valid (c := cert_26539) (by decide)
theorem prime_26557 : Nat.Prime 26557 := prime_of_valid (c := cert_26557) (by decide)
theorem prime_26561 : Nat.Prime 26561 := prime_of_valid (c := cert_26561) (by decide)
theorem prime_26573 : Nat.Prime 26573 := prime_of_valid (c := cert_26573) (by decide)
theorem prime_26591 : Nat.Prime 26591 := prime_of_valid (c := cert_26591) (by decide)
theorem prime_26597 : Nat.Prime 26597 := prime_of_valid (c := cert_26597) (by decide)
theorem prime_26627 : Nat.Prime 26627 := prime_of_valid (c := cert_26627) (by decide)
theorem prime_26633 : Nat.Prime 26633 := prime_of_valid (c := cert_26633) (by decide)
theorem prime_26641 : Nat.Prime 26641 := prime_of_valid (c := cert_26641) (by decide)
theorem prime_26647 : Nat.Prime 26647 := prime_of_valid (c := cert_26647) (by decide)
theorem prime_26669 : Nat.Prime 26669 := prime_of_valid (c := cert_26669) (by decide)
theorem prime_26681 : Nat.Prime 26681 := prime_of_valid (c := cert_26681) (by decide)
theorem prime_26683 : Nat.Prime 26683 := prime_of_valid (c := cert_26683) (by decide)
theorem prime_26687 : Nat.Prime 26687 := prime_of_valid (c := cert_26687) (by decide)
theorem prime_26693 : Nat.Prime 26693 := prime_of_valid (c := cert_26693) (by decide)
theorem prime_26699 : Nat.Prime 26699 := prime_of_valid (c := cert_26699) (by decide)
theorem prime_26701 : Nat.Prime 26701 := prime_of_valid (c := cert_26701) (by decide)
theorem prime_26711 : Nat.Prime 26711 := prime_of_valid (c := cert_26711) (by decide)
theorem prime_26713 : Nat.Prime 26713 := prime_of_valid (c := cert_26713) (by decide)
theorem prime_26717 : Nat.Prime 26717 := prime_of_valid (c := cert_26717) (by decide)
theorem prime_26723 : Nat.Prime 26723 := prime_of_valid (c := cert_26723) (by decide)
theorem prime_26729 : Nat.Prime 26729 := prime_of_valid (c := cert_26729) (by decide)
theorem prime_26731 : Nat.Prime 26731 := prime_of_valid (c := cert_26731) (by decide)
theorem prime_26737 : Nat.Prime 26737 := prime_of_valid (c := cert_26737) (by decide)
theorem prime_26759 : Nat.Prime 26759 := prime_of_valid (c := cert_26759) (by decide)
theorem prime_26777 : Nat.Prime 26777 := prime_of_valid (c := cert_26777) (by decide)
theorem prime_26783 : Nat.Prime 26783 := prime_of_valid (c := cert_26783) (by decide)
theorem prime_26801 : Nat.Prime 26801 := prime_of_valid (c := cert_26801) (by decide)
theorem prime_26813 : Nat.Prime 26813 := prime_of_valid (c := cert_26813) (by decide)
theorem prime_26821 : Nat.Prime 26821 := prime_of_valid (c := cert_26821) (by decide)
theorem prime_26833 : Nat.Prime 26833 := prime_of_valid (c := cert_26833) (by decide)
theorem prime_26839 : Nat.Prime 26839 := prime_of_valid (c := cert_26839) (by decide)
theorem prime_26849 : Nat.Prime 26849 := prime_of_valid (c := cert_26849) (by decide)
theorem prime_26861 : Nat.Prime 26861 := prime_of_valid (c := cert_26861) (by decide)
theorem prime_26863 : Nat.Prime 26863 := prime_of_valid (c := cert_26863) (by decide)
theorem prime_26879 : Nat.Prime 26879 := prime_of_valid (c := cert_26879) (by decide)
theorem prime_26881 : Nat.Prime 26881 := prime_of_valid (c := cert_26881) (by decide)
theorem prime_26891 : Nat.Prime 26891 := prime_of_valid (c := cert_26891) (by decide)
theorem prime_26893 : Nat.Prime 26893 := prime_of_valid (c := cert_26893) (by decide)
theorem prime_26903 : Nat.Prime 26903 := prime_of_valid (c := cert_26903) (by decide)
theorem prime_26921 : Nat.Prime 26921 := prime_of_valid (c := cert_26921) (by decide)
theorem prime_26927 : Nat.Prime 26927 := prime_of_valid (c := cert_26927) (by decide)
theorem prime_26947 : Nat.Prime 26947 := prime_of_valid (c := cert_26947) (by decide)
theorem prime_26951 : Nat.Prime 26951 := prime_of_valid (c := cert_26951) (by decide)
theorem prime_26953 : Nat.Prime 26953 := prime_of_valid (c := cert_26953) (by decide)
theorem prime_26959 : Nat.Prime 26959 := prime_of_valid (c := cert_26959) (by decide)
theorem prime_26981 : Nat.Prime 26981 := prime_of_valid (c := cert_26981) (by decide)
theorem prime_26987 : Nat.Prime 26987 := prime_of_valid (c := cert_26987) (by decide)
theorem prime_26993 : Nat.Prime 26993 := prime_of_valid (c := cert_26993) (by decide)
theorem prime_27011 : Nat.Prime 27011 := prime_of_valid (c := cert_27011) (by decide)
theorem prime_27017 : Nat.Prime 27017 := prime_of_valid (c := cert_27017) (by decide)
theorem prime_27031 : Nat.Prime 27031 := prime_of_valid (c := cert_27031) (by decide)
theorem prime_27043 : Nat.Prime 27043 := prime_of_valid (c := cert_27043) (by decide)
theorem prime_27059 : Nat.Prime 27059 := prime_of_valid (c := cert_27059) (by decide)
theorem prime_27061 : Nat.Prime 27061 := prime_of_valid (c := cert_27061) (by decide)
theorem prime_27067 : Nat.Prime 27067 := prime_of_valid (c := cert_27067) (by decide)
theorem prime_27073 : Nat.Prime 27073 := prime_of_valid (c := cert_27073) (by decide)
theorem prime_27077 : Nat.Prime 27077 := prime_of_valid (c := cert_27077) (by decide)
theorem prime_27091 : Nat.Prime 27091 := prime_of_valid (c := cert_27091) (by decide)
theorem prime_27103 : Nat.Prime 27103 := prime_of_valid (c := cert_27103) (by decide)
theorem prime_27107 : Nat.Prime 27107 := prime_of_valid (c := cert_27107) (by decide)
theorem prime_27109 : Nat.Prime 27109 := prime_of_valid (c := cert_27109) (by decide)
theorem prime_27127 : Nat.Prime 27127 := prime_of_valid (c := cert_27127) (by decide)
theorem prime_27143 : Nat.Prime 27143 := prime_of_valid (c := cert_27143) (by decide)
theorem prime_27179 : Nat.Prime 27179 := prime_of_valid (c := cert_27179) (by decide)
theorem prime_27191 : Nat.Prime 27191 := prime_of_valid (c := cert_27191) (by decide)
theorem prime_27197 : Nat.Prime 27197 := prime_of_valid (c := cert_27197) (by decide)
theorem prime_27211 : Nat.Prime 27211 := prime_of_valid (c := cert_27211) (by decide)
theorem prime_27239 : Nat.Prime 27239 := prime_of_valid (c := cert_27239) (by decide)
theorem prime_27241 : Nat.Prime 27241 := prime_of_valid (c := cert_27241) (by decide)
theorem prime_27253 : Nat.Prime 27253 := prime_of_valid (c := cert_27253) (by decide)
theorem prime_27259 : Nat.Prime 27259 := prime_of_valid (c := cert_27259) (by decide)
theorem prime_27271 : Nat.Prime 27271 := prime_of_valid (c := cert_27271) (by decide)
theorem prime_27277 : Nat.Prime 27277 := prime_of_valid (c := cert_27277) (by decide)
theorem prime_27281 : Nat.Prime 27281 := prime_of_valid (c := cert_27281) (by decide)
theorem prime_27283 : Nat.Prime 27283 := prime_of_valid (c := cert_27283) (by decide)
theorem prime_27299 : Nat.Prime 27299 := prime_of_valid (c := cert_27299) (by decide)
theorem prime_27329 : Nat.Prime 27329 := prime_of_valid (c := cert_27329) (by decide)
theorem prime_27337 : Nat.Prime 27337 := prime_of_valid (c := cert_27337) (by decide)
theorem prime_27361 : Nat.Prime 27361 := prime_of_valid (c := cert_27361) (by decide)
theorem prime_27367 : Nat.Prime 27367 := prime_of_valid (c := cert_27367) (by decide)
theorem prime_27397 : Nat.Prime 27397 := prime_of_valid (c := cert_27397) (by decide)
theorem prime_27407 : Nat.Prime 27407 := prime_of_valid (c := cert_27407) (by decide)
theorem prime_27409 : Nat.Prime 27409 := prime_of_valid (c := cert_27409) (by decide)
theorem prime_27427 : Nat.Prime 27427 := prime_of_valid (c := cert_27427) (by decide)
theorem prime_27431 : Nat.Prime 27431 := prime_of_valid (c := cert_27431) (by decide)
theorem prime_27437 : Nat.Prime 27437 := prime_of_valid (c := cert_27437) (by decide)
theorem prime_27449 : Nat.Prime 27449 := prime_of_valid (c := cert_27449) (by decide)
theorem prime_27457 : Nat.Prime 27457 := prime_of_valid (c := cert_27457) (by decide)
theorem prime_27479 : Nat.Prime 27479 := prime_of_valid (c := cert_27479) (by decide)
theorem prime_27481 : Nat.Prime 27481 := prime_of_valid (c := cert_27481) (by decide)
theorem prime_27487 : Nat.Prime 27487 := prime_of_valid (c := cert_27487) (by decide)
theorem prime_27509 : Nat.Prime 27509 := prime_of_valid (c := cert_27509) (by decide)
theorem prime_27527 : Nat.Prime 27527 := prime_of_valid (c := cert_27527) (by decide)
theorem prime_27529 : Nat.Prime 27529 := prime_of_valid (c := cert_27529) (by decide)
theorem prime_27539 : Nat.Prime 27539 := prime_of_valid (c := cert_27539) (by decide)
theorem prime_27541 : Nat.Prime 27541 := prime_of_valid (c := cert_27541) (by decide)
theorem prime_27551 : Nat.Prime 27551 := prime_of_valid (c := cert_27551) (by decide)
theorem prime_27581 : Nat.Prime 27581 := prime_of_valid (c := cert_27581) (by decide)
theorem prime_27583 : Nat.Prime 27583 := prime_of_valid (c := cert_27583) (by decide)
theorem prime_27611 : Nat.Prime 27611 := prime_of_valid (c := cert_27611) (by decide)
theorem prime_27617 : Nat.Prime 27617 := prime_of_valid (c := cert_27617) (by decide)

#print axioms Elkies28.PrattData.prime_27617

end Elkies28.PrattData
