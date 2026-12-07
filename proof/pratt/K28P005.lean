import PrattCompact
import pratt.K28P000
import pratt.K28P001
import pratt.K28P002
import pratt.K28P003

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.PrattData
open Elkies28.PrattCompact

def cert_50123 : Cert := ⟨50123, 2, [(2, 1, cert_2), (19, 1, cert_19), (1319, 1, cert_1319)]⟩
def cert_50131 : Cert := ⟨50131, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (557, 1, cert_557)]⟩
def cert_50147 : Cert := ⟨50147, 2, [(2, 1, cert_2), (25073, 1, cert_25073)]⟩
def cert_50177 : Cert := ⟨50177, 3, [(2, 10, cert_2), (7, 2, cert_7)]⟩
def cert_50207 : Cert := ⟨50207, 5, [(2, 1, cert_2), (13, 1, cert_13), (1931, 1, cert_1931)]⟩
def cert_50221 : Cert := ⟨50221, 13, [(2, 2, cert_2), (3, 4, cert_3), (5, 1, cert_5), (31, 1, cert_31)]⟩
def cert_50227 : Cert := ⟨50227, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (761, 1, cert_761)]⟩
def cert_50231 : Cert := ⟨50231, 11, [(2, 1, cert_2), (5, 1, cert_5), (5023, 1, cert_5023)]⟩
def cert_50261 : Cert := ⟨50261, 3, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (359, 1, cert_359)]⟩
def cert_50263 : Cert := ⟨50263, 3, [(2, 1, cert_2), (3, 1, cert_3), (8377, 1, cert_8377)]⟩
def cert_50273 : Cert := ⟨50273, 3, [(2, 5, cert_2), (1571, 1, cert_1571)]⟩
def cert_50291 : Cert := ⟨50291, 2, [(2, 1, cert_2), (5, 1, cert_5), (47, 1, cert_47), (107, 1, cert_107)]⟩
def cert_50311 : Cert := ⟨50311, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (13, 1, cert_13), (43, 1, cert_43)]⟩
def cert_50321 : Cert := ⟨50321, 6, [(2, 4, cert_2), (5, 1, cert_5), (17, 1, cert_17), (37, 1, cert_37)]⟩
def cert_50329 : Cert := ⟨50329, 7, [(2, 3, cert_2), (3, 3, cert_3), (233, 1, cert_233)]⟩
def cert_50333 : Cert := ⟨50333, 2, [(2, 2, cert_2), (12583, 1, cert_12583)]⟩
def cert_50341 : Cert := ⟨50341, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (839, 1, cert_839)]⟩
def cert_50359 : Cert := ⟨50359, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (109, 1, cert_109)]⟩
def cert_50363 : Cert := ⟨50363, 2, [(2, 1, cert_2), (13, 2, cert_13), (149, 1, cert_149)]⟩
def cert_50377 : Cert := ⟨50377, 5, [(2, 3, cert_2), (3, 1, cert_3), (2099, 1, cert_2099)]⟩
def cert_50383 : Cert := ⟨50383, 3, [(2, 1, cert_2), (3, 4, cert_3), (311, 1, cert_311)]⟩
def cert_50387 : Cert := ⟨50387, 2, [(2, 1, cert_2), (7, 1, cert_7), (59, 1, cert_59), (61, 1, cert_61)]⟩
def cert_50411 : Cert := ⟨50411, 2, [(2, 1, cert_2), (5, 1, cert_5), (71, 2, cert_71)]⟩
def cert_50417 : Cert := ⟨50417, 3, [(2, 4, cert_2), (23, 1, cert_23), (137, 1, cert_137)]⟩
def cert_50423 : Cert := ⟨50423, 5, [(2, 1, cert_2), (17, 1, cert_17), (1483, 1, cert_1483)]⟩
def cert_50441 : Cert := ⟨50441, 6, [(2, 3, cert_2), (5, 1, cert_5), (13, 1, cert_13), (97, 1, cert_97)]⟩
def cert_50459 : Cert := ⟨50459, 2, [(2, 1, cert_2), (25229, 1, cert_25229)]⟩
def cert_50461 : Cert := ⟨50461, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (29, 2, cert_29)]⟩
def cert_50497 : Cert := ⟨50497, 5, [(2, 6, cert_2), (3, 1, cert_3), (263, 1, cert_263)]⟩
def cert_50503 : Cert := ⟨50503, 5, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (443, 1, cert_443)]⟩
def cert_50513 : Cert := ⟨50513, 3, [(2, 4, cert_2), (7, 1, cert_7), (11, 1, cert_11), (41, 1, cert_41)]⟩
def cert_50527 : Cert := ⟨50527, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (401, 1, cert_401)]⟩
def cert_50539 : Cert := ⟨50539, 2, [(2, 1, cert_2), (3, 1, cert_3), (8423, 1, cert_8423)]⟩
def cert_50543 : Cert := ⟨50543, 5, [(2, 1, cert_2), (37, 1, cert_37), (683, 1, cert_683)]⟩
def cert_50549 : Cert := ⟨50549, 2, [(2, 2, cert_2), (12637, 1, cert_12637)]⟩
def cert_50551 : Cert := ⟨50551, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (337, 1, cert_337)]⟩
def cert_50581 : Cert := ⟨50581, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (281, 1, cert_281)]⟩
def cert_50591 : Cert := ⟨50591, 7, [(2, 1, cert_2), (5, 1, cert_5), (5059, 1, cert_5059)]⟩
def cert_50599 : Cert := ⟨50599, 3, [(2, 1, cert_2), (3, 3, cert_3), (937, 1, cert_937)]⟩
def cert_50627 : Cert := ⟨50627, 2, [(2, 1, cert_2), (17, 1, cert_17), (1489, 1, cert_1489)]⟩
def cert_50647 : Cert := ⟨50647, 3, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (367, 1, cert_367)]⟩
def cert_50651 : Cert := ⟨50651, 2, [(2, 1, cert_2), (5, 2, cert_5), (1013, 1, cert_1013)]⟩
def cert_50671 : Cert := ⟨50671, 11, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (563, 1, cert_563)]⟩
def cert_50683 : Cert := ⟨50683, 2, [(2, 1, cert_2), (3, 1, cert_3), (8447, 1, cert_8447)]⟩
def cert_50707 : Cert := ⟨50707, 3, [(2, 1, cert_2), (3, 4, cert_3), (313, 1, cert_313)]⟩
def cert_50723 : Cert := ⟨50723, 2, [(2, 1, cert_2), (7, 1, cert_7), (3623, 1, cert_3623)]⟩
def cert_50741 : Cert := ⟨50741, 2, [(2, 2, cert_2), (5, 1, cert_5), (43, 1, cert_43), (59, 1, cert_59)]⟩
def cert_50773 : Cert := ⟨50773, 11, [(2, 2, cert_2), (3, 1, cert_3), (4231, 1, cert_4231)]⟩
def cert_50777 : Cert := ⟨50777, 3, [(2, 3, cert_2), (11, 1, cert_11), (577, 1, cert_577)]⟩
def cert_50789 : Cert := ⟨50789, 2, [(2, 2, cert_2), (12697, 1, cert_12697)]⟩
def cert_50821 : Cert := ⟨50821, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (11, 2, cert_11)]⟩
def cert_50833 : Cert := ⟨50833, 7, [(2, 4, cert_2), (3, 2, cert_3), (353, 1, cert_353)]⟩
def cert_50839 : Cert := ⟨50839, 3, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (229, 1, cert_229)]⟩
def cert_50849 : Cert := ⟨50849, 3, [(2, 5, cert_2), (7, 1, cert_7), (227, 1, cert_227)]⟩
def cert_50857 : Cert := ⟨50857, 19, [(2, 3, cert_2), (3, 1, cert_3), (13, 1, cert_13), (163, 1, cert_163)]⟩
def cert_50873 : Cert := ⟨50873, 3, [(2, 3, cert_2), (6359, 1, cert_6359)]⟩
def cert_50891 : Cert := ⟨50891, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (727, 1, cert_727)]⟩
def cert_50893 : Cert := ⟨50893, 2, [(2, 2, cert_2), (3, 1, cert_3), (4241, 1, cert_4241)]⟩
def cert_50909 : Cert := ⟨50909, 2, [(2, 2, cert_2), (11, 1, cert_11), (13, 1, cert_13), (89, 1, cert_89)]⟩
def cert_50923 : Cert := ⟨50923, 2, [(2, 1, cert_2), (3, 3, cert_3), (23, 1, cert_23), (41, 1, cert_41)]⟩
def cert_50929 : Cert := ⟨50929, 11, [(2, 4, cert_2), (3, 1, cert_3), (1061, 1, cert_1061)]⟩
def cert_50951 : Cert := ⟨50951, 23, [(2, 1, cert_2), (5, 2, cert_5), (1019, 1, cert_1019)]⟩
def cert_50957 : Cert := ⟨50957, 2, [(2, 2, cert_2), (12739, 1, cert_12739)]⟩
def cert_50969 : Cert := ⟨50969, 3, [(2, 3, cert_2), (23, 1, cert_23), (277, 1, cert_277)]⟩
def cert_50971 : Cert := ⟨50971, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1699, 1, cert_1699)]⟩
def cert_50989 : Cert := ⟨50989, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (607, 1, cert_607)]⟩
def cert_50993 : Cert := ⟨50993, 3, [(2, 4, cert_2), (3187, 1, cert_3187)]⟩
def cert_51001 : Cert := ⟨51001, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 3, cert_5), (17, 1, cert_17)]⟩
def cert_51031 : Cert := ⟨51031, 3, [(2, 1, cert_2), (3, 6, cert_3), (5, 1, cert_5), (7, 1, cert_7)]⟩
def cert_51043 : Cert := ⟨51043, 2, [(2, 1, cert_2), (3, 1, cert_3), (47, 1, cert_47), (181, 1, cert_181)]⟩
def cert_51047 : Cert := ⟨51047, 5, [(2, 1, cert_2), (25523, 1, cert_25523)]⟩
def cert_51059 : Cert := ⟨51059, 2, [(2, 1, cert_2), (7, 2, cert_7), (521, 1, cert_521)]⟩
def cert_51061 : Cert := ⟨51061, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (37, 1, cert_37)]⟩
def cert_51071 : Cert := ⟨51071, 11, [(2, 1, cert_2), (5, 1, cert_5), (5107, 1, cert_5107)]⟩
def cert_51133 : Cert := ⟨51133, 2, [(2, 2, cert_2), (3, 1, cert_3), (4261, 1, cert_4261)]⟩
def cert_51137 : Cert := ⟨51137, 3, [(2, 6, cert_2), (17, 1, cert_17), (47, 1, cert_47)]⟩
def cert_51151 : Cert := ⟨51151, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (11, 1, cert_11), (31, 1, cert_31)]⟩
def cert_51157 : Cert := ⟨51157, 5, [(2, 2, cert_2), (3, 2, cert_3), (7, 2, cert_7), (29, 1, cert_29)]⟩
def cert_51169 : Cert := ⟨51169, 14, [(2, 5, cert_2), (3, 1, cert_3), (13, 1, cert_13), (41, 1, cert_41)]⟩
def cert_51193 : Cert := ⟨51193, 5, [(2, 3, cert_2), (3, 4, cert_3), (79, 1, cert_79)]⟩
def cert_51197 : Cert := ⟨51197, 2, [(2, 2, cert_2), (12799, 1, cert_12799)]⟩
def cert_51199 : Cert := ⟨51199, 12, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (23, 1, cert_23), (53, 1, cert_53)]⟩
def cert_51203 : Cert := ⟨51203, 2, [(2, 1, cert_2), (25601, 1, cert_25601)]⟩
def cert_51217 : Cert := ⟨51217, 5, [(2, 4, cert_2), (3, 1, cert_3), (11, 1, cert_11), (97, 1, cert_97)]⟩
def cert_51229 : Cert := ⟨51229, 2, [(2, 2, cert_2), (3, 2, cert_3), (1423, 1, cert_1423)]⟩
def cert_51239 : Cert := ⟨51239, 23, [(2, 1, cert_2), (11, 1, cert_11), (17, 1, cert_17), (137, 1, cert_137)]⟩
def cert_51241 : Cert := ⟨51241, 17, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (61, 1, cert_61)]⟩
def cert_51257 : Cert := ⟨51257, 3, [(2, 3, cert_2), (43, 1, cert_43), (149, 1, cert_149)]⟩
def cert_51263 : Cert := ⟨51263, 5, [(2, 1, cert_2), (19, 2, cert_19), (71, 1, cert_71)]⟩
def cert_51283 : Cert := ⟨51283, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (11, 1, cert_11), (37, 1, cert_37)]⟩
def cert_51287 : Cert := ⟨51287, 5, [(2, 1, cert_2), (25643, 1, cert_25643)]⟩
def cert_51329 : Cert := ⟨51329, 3, [(2, 7, cert_2), (401, 1, cert_401)]⟩
def cert_51341 : Cert := ⟨51341, 2, [(2, 2, cert_2), (5, 1, cert_5), (17, 1, cert_17), (151, 1, cert_151)]⟩
def cert_51343 : Cert := ⟨51343, 5, [(2, 1, cert_2), (3, 1, cert_3), (43, 1, cert_43), (199, 1, cert_199)]⟩
def cert_51347 : Cert := ⟨51347, 2, [(2, 1, cert_2), (25673, 1, cert_25673)]⟩
def cert_51349 : Cert := ⟨51349, 10, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (389, 1, cert_389)]⟩
def cert_51361 : Cert := ⟨51361, 37, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (107, 1, cert_107)]⟩
def cert_51383 : Cert := ⟨51383, 5, [(2, 1, cert_2), (23, 1, cert_23), (1117, 1, cert_1117)]⟩
def cert_51407 : Cert := ⟨51407, 5, [(2, 1, cert_2), (25703, 1, cert_25703)]⟩
def cert_51413 : Cert := ⟨51413, 2, [(2, 2, cert_2), (12853, 1, cert_12853)]⟩
def cert_51421 : Cert := ⟨51421, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (857, 1, cert_857)]⟩
def cert_51427 : Cert := ⟨51427, 2, [(2, 1, cert_2), (3, 2, cert_3), (2857, 1, cert_2857)]⟩
def cert_51431 : Cert := ⟨51431, 7, [(2, 1, cert_2), (5, 1, cert_5), (37, 1, cert_37), (139, 1, cert_139)]⟩
def cert_51439 : Cert := ⟨51439, 3, [(2, 1, cert_2), (3, 1, cert_3), (8573, 1, cert_8573)]⟩
def cert_51449 : Cert := ⟨51449, 3, [(2, 3, cert_2), (59, 1, cert_59), (109, 1, cert_109)]⟩
def cert_51461 : Cert := ⟨51461, 2, [(2, 2, cert_2), (5, 1, cert_5), (31, 1, cert_31), (83, 1, cert_83)]⟩
def cert_51473 : Cert := ⟨51473, 3, [(2, 4, cert_2), (3217, 1, cert_3217)]⟩
def cert_51479 : Cert := ⟨51479, 7, [(2, 1, cert_2), (7, 1, cert_7), (3677, 1, cert_3677)]⟩
def cert_51481 : Cert := ⟨51481, 17, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (11, 1, cert_11), (13, 1, cert_13)]⟩
def cert_51487 : Cert := ⟨51487, 3, [(2, 1, cert_2), (3, 1, cert_3), (8581, 1, cert_8581)]⟩
def cert_51503 : Cert := ⟨51503, 5, [(2, 1, cert_2), (11, 1, cert_11), (2341, 1, cert_2341)]⟩
def cert_51511 : Cert := ⟨51511, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (101, 1, cert_101)]⟩
def cert_51517 : Cert := ⟨51517, 6, [(2, 2, cert_2), (3, 5, cert_3), (53, 1, cert_53)]⟩
def cert_51521 : Cert := ⟨51521, 3, [(2, 6, cert_2), (5, 1, cert_5), (7, 1, cert_7), (23, 1, cert_23)]⟩
def cert_51539 : Cert := ⟨51539, 2, [(2, 1, cert_2), (73, 1, cert_73), (353, 1, cert_353)]⟩
def cert_51563 : Cert := ⟨51563, 2, [(2, 1, cert_2), (7, 1, cert_7), (29, 1, cert_29), (127, 1, cert_127)]⟩
def cert_51577 : Cert := ⟨51577, 10, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (307, 1, cert_307)]⟩
def cert_51581 : Cert := ⟨51581, 2, [(2, 2, cert_2), (5, 1, cert_5), (2579, 1, cert_2579)]⟩
def cert_51593 : Cert := ⟨51593, 3, [(2, 3, cert_2), (6449, 1, cert_6449)]⟩
def cert_51599 : Cert := ⟨51599, 7, [(2, 1, cert_2), (25799, 1, cert_25799)]⟩
def cert_51607 : Cert := ⟨51607, 3, [(2, 1, cert_2), (3, 2, cert_3), (47, 1, cert_47), (61, 1, cert_61)]⟩
def cert_51613 : Cert := ⟨51613, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (17, 1, cert_17), (23, 1, cert_23)]⟩
def cert_51631 : Cert := ⟨51631, 15, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1721, 1, cert_1721)]⟩
def cert_51637 : Cert := ⟨51637, 5, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (331, 1, cert_331)]⟩
def cert_51647 : Cert := ⟨51647, 7, [(2, 1, cert_2), (7, 2, cert_7), (17, 1, cert_17), (31, 1, cert_31)]⟩
def cert_51659 : Cert := ⟨51659, 2, [(2, 1, cert_2), (23, 1, cert_23), (1123, 1, cert_1123)]⟩
def cert_51679 : Cert := ⟨51679, 6, [(2, 1, cert_2), (3, 4, cert_3), (11, 1, cert_11), (29, 1, cert_29)]⟩
def cert_51683 : Cert := ⟨51683, 2, [(2, 1, cert_2), (25841, 1, cert_25841)]⟩
def cert_51691 : Cert := ⟨51691, 10, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1723, 1, cert_1723)]⟩
def cert_51713 : Cert := ⟨51713, 3, [(2, 9, cert_2), (101, 1, cert_101)]⟩
def cert_51721 : Cert := ⟨51721, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (431, 1, cert_431)]⟩
def cert_51749 : Cert := ⟨51749, 2, [(2, 2, cert_2), (17, 1, cert_17), (761, 1, cert_761)]⟩
def cert_51767 : Cert := ⟨51767, 5, [(2, 1, cert_2), (11, 1, cert_11), (13, 1, cert_13), (181, 1, cert_181)]⟩
def cert_51769 : Cert := ⟨51769, 19, [(2, 3, cert_2), (3, 2, cert_3), (719, 1, cert_719)]⟩
def cert_51787 : Cert := ⟨51787, 3, [(2, 1, cert_2), (3, 3, cert_3), (7, 1, cert_7), (137, 1, cert_137)]⟩
def cert_51797 : Cert := ⟨51797, 3, [(2, 2, cert_2), (23, 1, cert_23), (563, 1, cert_563)]⟩
def cert_51803 : Cert := ⟨51803, 2, [(2, 1, cert_2), (59, 1, cert_59), (439, 1, cert_439)]⟩
def cert_51817 : Cert := ⟨51817, 10, [(2, 3, cert_2), (3, 1, cert_3), (17, 1, cert_17), (127, 1, cert_127)]⟩
def cert_51827 : Cert := ⟨51827, 2, [(2, 1, cert_2), (25913, 1, cert_25913)]⟩
def cert_51829 : Cert := ⟨51829, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (617, 1, cert_617)]⟩
def cert_51839 : Cert := ⟨51839, 7, [(2, 1, cert_2), (25919, 1, cert_25919)]⟩
def cert_51859 : Cert := ⟨51859, 3, [(2, 1, cert_2), (3, 2, cert_3), (43, 1, cert_43), (67, 1, cert_67)]⟩
def cert_51893 : Cert := ⟨51893, 2, [(2, 2, cert_2), (12973, 1, cert_12973)]⟩
def cert_51899 : Cert := ⟨51899, 2, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (337, 1, cert_337)]⟩
def cert_51907 : Cert := ⟨51907, 11, [(2, 1, cert_2), (3, 1, cert_3), (41, 1, cert_41), (211, 1, cert_211)]⟩
def cert_51913 : Cert := ⟨51913, 10, [(2, 3, cert_2), (3, 2, cert_3), (7, 1, cert_7), (103, 1, cert_103)]⟩
def cert_51929 : Cert := ⟨51929, 3, [(2, 3, cert_2), (6491, 1, cert_6491)]⟩
def cert_51941 : Cert := ⟨51941, 3, [(2, 2, cert_2), (5, 1, cert_5), (7, 2, cert_7), (53, 1, cert_53)]⟩
def cert_51949 : Cert := ⟨51949, 2, [(2, 2, cert_2), (3, 3, cert_3), (13, 1, cert_13), (37, 1, cert_37)]⟩
def cert_51971 : Cert := ⟨51971, 2, [(2, 1, cert_2), (5, 1, cert_5), (5197, 1, cert_5197)]⟩
def cert_51973 : Cert := ⟨51973, 2, [(2, 2, cert_2), (3, 1, cert_3), (61, 1, cert_61), (71, 1, cert_71)]⟩
def cert_51977 : Cert := ⟨51977, 3, [(2, 3, cert_2), (73, 1, cert_73), (89, 1, cert_89)]⟩
def cert_51991 : Cert := ⟨51991, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1733, 1, cert_1733)]⟩
def cert_52051 : Cert := ⟨52051, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (347, 1, cert_347)]⟩
def cert_52057 : Cert := ⟨52057, 7, [(2, 3, cert_2), (3, 3, cert_3), (241, 1, cert_241)]⟩
def cert_52067 : Cert := ⟨52067, 2, [(2, 1, cert_2), (7, 1, cert_7), (3719, 1, cert_3719)]⟩
def cert_52069 : Cert := ⟨52069, 2, [(2, 2, cert_2), (3, 1, cert_3), (4339, 1, cert_4339)]⟩
def cert_52081 : Cert := ⟨52081, 17, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (31, 1, cert_31)]⟩
def cert_52103 : Cert := ⟨52103, 5, [(2, 1, cert_2), (109, 1, cert_109), (239, 1, cert_239)]⟩
def cert_52121 : Cert := ⟨52121, 3, [(2, 3, cert_2), (5, 1, cert_5), (1303, 1, cert_1303)]⟩
def cert_52127 : Cert := ⟨52127, 5, [(2, 1, cert_2), (67, 1, cert_67), (389, 1, cert_389)]⟩
def cert_52147 : Cert := ⟨52147, 2, [(2, 1, cert_2), (3, 2, cert_3), (2897, 1, cert_2897)]⟩
def cert_52153 : Cert := ⟨52153, 5, [(2, 3, cert_2), (3, 1, cert_3), (41, 1, cert_41), (53, 1, cert_53)]⟩
def cert_52163 : Cert := ⟨52163, 2, [(2, 1, cert_2), (11, 1, cert_11), (2371, 1, cert_2371)]⟩
def cert_52183 : Cert := ⟨52183, 3, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (223, 1, cert_223)]⟩
def cert_52189 : Cert := ⟨52189, 13, [(2, 2, cert_2), (3, 1, cert_3), (4349, 1, cert_4349)]⟩
def cert_52201 : Cert := ⟨52201, 17, [(2, 3, cert_2), (3, 2, cert_3), (5, 2, cert_5), (29, 1, cert_29)]⟩
def cert_52237 : Cert := ⟨52237, 6, [(2, 2, cert_2), (3, 2, cert_3), (1451, 1, cert_1451)]⟩
def cert_52249 : Cert := ⟨52249, 13, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (311, 1, cert_311)]⟩
def cert_52259 : Cert := ⟨52259, 2, [(2, 1, cert_2), (17, 1, cert_17), (29, 1, cert_29), (53, 1, cert_53)]⟩
def cert_52267 : Cert := ⟨52267, 2, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (281, 1, cert_281)]⟩
def cert_52289 : Cert := ⟨52289, 3, [(2, 6, cert_2), (19, 1, cert_19), (43, 1, cert_43)]⟩
def cert_52291 : Cert := ⟨52291, 7, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (83, 1, cert_83)]⟩
def cert_52313 : Cert := ⟨52313, 3, [(2, 3, cert_2), (13, 1, cert_13), (503, 1, cert_503)]⟩
def cert_52321 : Cert := ⟨52321, 17, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (109, 1, cert_109)]⟩
def cert_52361 : Cert := ⟨52361, 6, [(2, 3, cert_2), (5, 1, cert_5), (7, 1, cert_7), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_52363 : Cert := ⟨52363, 5, [(2, 1, cert_2), (3, 2, cert_3), (2909, 1, cert_2909)]⟩
def cert_52369 : Cert := ⟨52369, 13, [(2, 4, cert_2), (3, 1, cert_3), (1091, 1, cert_1091)]⟩
def cert_52379 : Cert := ⟨52379, 2, [(2, 1, cert_2), (26189, 1, cert_26189)]⟩
def cert_52387 : Cert := ⟨52387, 2, [(2, 1, cert_2), (3, 1, cert_3), (8731, 1, cert_8731)]⟩
def cert_52391 : Cert := ⟨52391, 11, [(2, 1, cert_2), (5, 1, cert_5), (13, 2, cert_13), (31, 1, cert_31)]⟩
def cert_52433 : Cert := ⟨52433, 3, [(2, 4, cert_2), (29, 1, cert_29), (113, 1, cert_113)]⟩
def cert_52453 : Cert := ⟨52453, 2, [(2, 2, cert_2), (3, 2, cert_3), (31, 1, cert_31), (47, 1, cert_47)]⟩
def cert_52457 : Cert := ⟨52457, 3, [(2, 3, cert_2), (79, 1, cert_79), (83, 1, cert_83)]⟩
def cert_52489 : Cert := ⟨52489, 7, [(2, 3, cert_2), (3, 8, cert_3)]⟩
def cert_52501 : Cert := ⟨52501, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 4, cert_5), (7, 1, cert_7)]⟩
def cert_52511 : Cert := ⟨52511, 7, [(2, 1, cert_2), (5, 1, cert_5), (59, 1, cert_59), (89, 1, cert_89)]⟩
def cert_52517 : Cert := ⟨52517, 2, [(2, 2, cert_2), (19, 1, cert_19), (691, 1, cert_691)]⟩
def cert_52529 : Cert := ⟨52529, 3, [(2, 4, cert_2), (7, 2, cert_7), (67, 1, cert_67)]⟩
def cert_52541 : Cert := ⟨52541, 2, [(2, 2, cert_2), (5, 1, cert_5), (37, 1, cert_37), (71, 1, cert_71)]⟩
def cert_52553 : Cert := ⟨52553, 3, [(2, 3, cert_2), (6569, 1, cert_6569)]⟩
def cert_52561 : Cert := ⟨52561, 7, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (73, 1, cert_73)]⟩
def cert_52567 : Cert := ⟨52567, 3, [(2, 1, cert_2), (3, 1, cert_3), (8761, 1, cert_8761)]⟩
def cert_52571 : Cert := ⟨52571, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (751, 1, cert_751)]⟩
def cert_52579 : Cert := ⟨52579, 2, [(2, 1, cert_2), (3, 2, cert_3), (23, 1, cert_23), (127, 1, cert_127)]⟩
def cert_52583 : Cert := ⟨52583, 5, [(2, 1, cert_2), (61, 1, cert_61), (431, 1, cert_431)]⟩
def cert_52609 : Cert := ⟨52609, 11, [(2, 7, cert_2), (3, 1, cert_3), (137, 1, cert_137)]⟩
def cert_52627 : Cert := ⟨52627, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (179, 1, cert_179)]⟩
def cert_52631 : Cert := ⟨52631, 13, [(2, 1, cert_2), (5, 1, cert_5), (19, 1, cert_19), (277, 1, cert_277)]⟩
def cert_52639 : Cert := ⟨52639, 3, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (283, 1, cert_283)]⟩
def cert_52667 : Cert := ⟨52667, 2, [(2, 1, cert_2), (17, 1, cert_17), (1549, 1, cert_1549)]⟩
def cert_52673 : Cert := ⟨52673, 3, [(2, 6, cert_2), (823, 1, cert_823)]⟩
def cert_52691 : Cert := ⟨52691, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (479, 1, cert_479)]⟩
def cert_52697 : Cert := ⟨52697, 3, [(2, 3, cert_2), (7, 1, cert_7), (941, 1, cert_941)]⟩
def cert_52709 : Cert := ⟨52709, 2, [(2, 2, cert_2), (13177, 1, cert_13177)]⟩
def cert_52711 : Cert := ⟨52711, 23, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (251, 1, cert_251)]⟩
def cert_52721 : Cert := ⟨52721, 3, [(2, 4, cert_2), (5, 1, cert_5), (659, 1, cert_659)]⟩
def cert_52727 : Cert := ⟨52727, 5, [(2, 1, cert_2), (41, 1, cert_41), (643, 1, cert_643)]⟩
def cert_52733 : Cert := ⟨52733, 2, [(2, 2, cert_2), (13183, 1, cert_13183)]⟩
def cert_52747 : Cert := ⟨52747, 3, [(2, 1, cert_2), (3, 1, cert_3), (59, 1, cert_59), (149, 1, cert_149)]⟩
def cert_52757 : Cert := ⟨52757, 2, [(2, 2, cert_2), (11, 2, cert_11), (109, 1, cert_109)]⟩
def cert_52783 : Cert := ⟨52783, 5, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (463, 1, cert_463)]⟩
def cert_52807 : Cert := ⟨52807, 5, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (677, 1, cert_677)]⟩
def cert_52813 : Cert := ⟨52813, 2, [(2, 2, cert_2), (3, 4, cert_3), (163, 1, cert_163)]⟩
def cert_52817 : Cert := ⟨52817, 3, [(2, 4, cert_2), (3301, 1, cert_3301)]⟩
def cert_52837 : Cert := ⟨52837, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (17, 1, cert_17), (37, 1, cert_37)]⟩
def cert_52861 : Cert := ⟨52861, 11, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (881, 1, cert_881)]⟩
def cert_52879 : Cert := ⟨52879, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1259, 1, cert_1259)]⟩
def cert_52883 : Cert := ⟨52883, 2, [(2, 1, cert_2), (137, 1, cert_137), (193, 1, cert_193)]⟩
def cert_52889 : Cert := ⟨52889, 3, [(2, 3, cert_2), (11, 1, cert_11), (601, 1, cert_601)]⟩
def cert_52901 : Cert := ⟨52901, 3, [(2, 2, cert_2), (5, 2, cert_5), (23, 2, cert_23)]⟩
def cert_52903 : Cert := ⟨52903, 3, [(2, 1, cert_2), (3, 2, cert_3), (2939, 1, cert_2939)]⟩
def cert_52919 : Cert := ⟨52919, 11, [(2, 1, cert_2), (26459, 1, cert_26459)]⟩
def cert_52937 : Cert := ⟨52937, 5, [(2, 3, cert_2), (13, 1, cert_13), (509, 1, cert_509)]⟩
def cert_52951 : Cert := ⟨52951, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (353, 1, cert_353)]⟩
def cert_52957 : Cert := ⟨52957, 5, [(2, 2, cert_2), (3, 2, cert_3), (1471, 1, cert_1471)]⟩
def cert_52963 : Cert := ⟨52963, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (97, 1, cert_97)]⟩
def cert_52973 : Cert := ⟨52973, 2, [(2, 2, cert_2), (17, 1, cert_17), (19, 1, cert_19), (41, 1, cert_41)]⟩
def cert_52981 : Cert := ⟨52981, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (883, 1, cert_883)]⟩
def cert_52999 : Cert := ⟨52999, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 2, cert_11), (73, 1, cert_73)]⟩
def cert_53003 : Cert := ⟨53003, 2, [(2, 1, cert_2), (26501, 1, cert_26501)]⟩
def cert_53017 : Cert := ⟨53017, 5, [(2, 3, cert_2), (3, 1, cert_3), (47, 2, cert_47)]⟩
def cert_53047 : Cert := ⟨53047, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (421, 1, cert_421)]⟩
def cert_53051 : Cert := ⟨53051, 6, [(2, 1, cert_2), (5, 2, cert_5), (1061, 1, cert_1061)]⟩
def cert_53069 : Cert := ⟨53069, 2, [(2, 2, cert_2), (13267, 1, cert_13267)]⟩
def cert_53077 : Cert := ⟨53077, 2, [(2, 2, cert_2), (3, 1, cert_3), (4423, 1, cert_4423)]⟩
def cert_53087 : Cert := ⟨53087, 5, [(2, 1, cert_2), (11, 1, cert_11), (19, 1, cert_19), (127, 1, cert_127)]⟩
def cert_53093 : Cert := ⟨53093, 2, [(2, 2, cert_2), (13, 1, cert_13), (1021, 1, cert_1021)]⟩
def cert_53101 : Cert := ⟨53101, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 2, cert_5), (59, 1, cert_59)]⟩
def cert_53113 : Cert := ⟨53113, 5, [(2, 3, cert_2), (3, 1, cert_3), (2213, 1, cert_2213)]⟩
def cert_53147 : Cert := ⟨53147, 2, [(2, 1, cert_2), (26573, 1, cert_26573)]⟩
def cert_53161 : Cert := ⟨53161, 14, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (443, 1, cert_443)]⟩
def cert_53171 : Cert := ⟨53171, 2, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (409, 1, cert_409)]⟩
def cert_53173 : Cert := ⟨53173, 18, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (211, 1, cert_211)]⟩
def cert_53189 : Cert := ⟨53189, 2, [(2, 2, cert_2), (13297, 1, cert_13297)]⟩
def cert_53197 : Cert := ⟨53197, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (13, 1, cert_13), (31, 1, cert_31)]⟩
def cert_53201 : Cert := ⟨53201, 3, [(2, 4, cert_2), (5, 2, cert_5), (7, 1, cert_7), (19, 1, cert_19)]⟩
def cert_53231 : Cert := ⟨53231, 23, [(2, 1, cert_2), (5, 1, cert_5), (5323, 1, cert_5323)]⟩
def cert_53233 : Cert := ⟨53233, 5, [(2, 4, cert_2), (3, 1, cert_3), (1109, 1, cert_1109)]⟩
def cert_53239 : Cert := ⟨53239, 3, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (467, 1, cert_467)]⟩
def cert_53267 : Cert := ⟨53267, 2, [(2, 1, cert_2), (26633, 1, cert_26633)]⟩
def cert_53269 : Cert := ⟨53269, 7, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (193, 1, cert_193)]⟩
def cert_53279 : Cert := ⟨53279, 7, [(2, 1, cert_2), (17, 1, cert_17), (1567, 1, cert_1567)]⟩
def cert_53281 : Cert := ⟨53281, 11, [(2, 5, cert_2), (3, 2, cert_3), (5, 1, cert_5), (37, 1, cert_37)]⟩
def cert_53299 : Cert := ⟨53299, 2, [(2, 1, cert_2), (3, 4, cert_3), (7, 1, cert_7), (47, 1, cert_47)]⟩
def cert_53309 : Cert := ⟨53309, 2, [(2, 2, cert_2), (13327, 1, cert_13327)]⟩
def cert_53323 : Cert := ⟨53323, 2, [(2, 1, cert_2), (3, 1, cert_3), (8887, 1, cert_8887)]⟩
def cert_53327 : Cert := ⟨53327, 5, [(2, 1, cert_2), (7, 1, cert_7), (13, 1, cert_13), (293, 1, cert_293)]⟩
def cert_53353 : Cert := ⟨53353, 7, [(2, 3, cert_2), (3, 3, cert_3), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_53359 : Cert := ⟨53359, 3, [(2, 1, cert_2), (3, 1, cert_3), (8893, 1, cert_8893)]⟩
def cert_53377 : Cert := ⟨53377, 5, [(2, 7, cert_2), (3, 1, cert_3), (139, 1, cert_139)]⟩
def cert_53381 : Cert := ⟨53381, 2, [(2, 2, cert_2), (5, 1, cert_5), (17, 1, cert_17), (157, 1, cert_157)]⟩
def cert_53401 : Cert := ⟨53401, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 2, cert_5), (89, 1, cert_89)]⟩
def cert_53411 : Cert := ⟨53411, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 2, cert_7), (109, 1, cert_109)]⟩
def cert_53419 : Cert := ⟨53419, 2, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (307, 1, cert_307)]⟩
def cert_53437 : Cert := ⟨53437, 2, [(2, 2, cert_2), (3, 1, cert_3), (61, 1, cert_61), (73, 1, cert_73)]⟩
def cert_53441 : Cert := ⟨53441, 3, [(2, 6, cert_2), (5, 1, cert_5), (167, 1, cert_167)]⟩
def cert_53453 : Cert := ⟨53453, 2, [(2, 2, cert_2), (7, 1, cert_7), (23, 1, cert_23), (83, 1, cert_83)]⟩
def cert_53479 : Cert := ⟨53479, 3, [(2, 1, cert_2), (3, 2, cert_3), (2971, 1, cert_2971)]⟩
def cert_53503 : Cert := ⟨53503, 3, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (241, 1, cert_241)]⟩
def cert_53507 : Cert := ⟨53507, 2, [(2, 1, cert_2), (31, 1, cert_31), (863, 1, cert_863)]⟩
def cert_53527 : Cert := ⟨53527, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (811, 1, cert_811)]⟩
def cert_53549 : Cert := ⟨53549, 2, [(2, 2, cert_2), (11, 1, cert_11), (1217, 1, cert_1217)]⟩
def cert_53551 : Cert := ⟨53551, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 2, cert_5), (7, 1, cert_7), (17, 1, cert_17)]⟩
def cert_53591 : Cert := ⟨53591, 13, [(2, 1, cert_2), (5, 1, cert_5), (23, 1, cert_23), (233, 1, cert_233)]⟩
def cert_53593 : Cert := ⟨53593, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (29, 1, cert_29)]⟩
def cert_53597 : Cert := ⟨53597, 2, [(2, 2, cert_2), (13399, 1, cert_13399)]⟩
def cert_53609 : Cert := ⟨53609, 3, [(2, 3, cert_2), (6701, 1, cert_6701)]⟩
def cert_53611 : Cert := ⟨53611, 10, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1787, 1, cert_1787)]⟩
def cert_53617 : Cert := ⟨53617, 5, [(2, 4, cert_2), (3, 1, cert_3), (1117, 1, cert_1117)]⟩
def cert_53623 : Cert := ⟨53623, 3, [(2, 1, cert_2), (3, 4, cert_3), (331, 1, cert_331)]⟩
def cert_53629 : Cert := ⟨53629, 6, [(2, 2, cert_2), (3, 1, cert_3), (41, 1, cert_41), (109, 1, cert_109)]⟩
def cert_53633 : Cert := ⟨53633, 3, [(2, 7, cert_2), (419, 1, cert_419)]⟩
def cert_53639 : Cert := ⟨53639, 11, [(2, 1, cert_2), (13, 1, cert_13), (2063, 1, cert_2063)]⟩
def cert_53653 : Cert := ⟨53653, 2, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (263, 1, cert_263)]⟩
def cert_53681 : Cert := ⟨53681, 3, [(2, 4, cert_2), (5, 1, cert_5), (11, 1, cert_11), (61, 1, cert_61)]⟩
def cert_53699 : Cert := ⟨53699, 2, [(2, 1, cert_2), (26849, 1, cert_26849)]⟩
def cert_53717 : Cert := ⟨53717, 2, [(2, 2, cert_2), (13, 1, cert_13), (1033, 1, cert_1033)]⟩
def cert_53719 : Cert := ⟨53719, 6, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1279, 1, cert_1279)]⟩
def cert_53731 : Cert := ⟨53731, 12, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (199, 1, cert_199)]⟩
def cert_53759 : Cert := ⟨53759, 17, [(2, 1, cert_2), (26879, 1, cert_26879)]⟩
def cert_53773 : Cert := ⟨53773, 2, [(2, 2, cert_2), (3, 1, cert_3), (4481, 1, cert_4481)]⟩
def cert_53777 : Cert := ⟨53777, 3, [(2, 4, cert_2), (3361, 1, cert_3361)]⟩
def cert_53783 : Cert := ⟨53783, 5, [(2, 1, cert_2), (26891, 1, cert_26891)]⟩
def cert_53791 : Cert := ⟨53791, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (163, 1, cert_163)]⟩
def cert_53813 : Cert := ⟨53813, 2, [(2, 2, cert_2), (11, 1, cert_11), (1223, 1, cert_1223)]⟩
def cert_53819 : Cert := ⟨53819, 2, [(2, 1, cert_2), (71, 1, cert_71), (379, 1, cert_379)]⟩
def cert_53831 : Cert := ⟨53831, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (769, 1, cert_769)]⟩
def cert_53849 : Cert := ⟨53849, 3, [(2, 3, cert_2), (53, 1, cert_53), (127, 1, cert_127)]⟩
def cert_53881 : Cert := ⟨53881, 31, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (449, 1, cert_449)]⟩
def cert_53887 : Cert := ⟨53887, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1283, 1, cert_1283)]⟩
def cert_53897 : Cert := ⟨53897, 3, [(2, 3, cert_2), (6737, 1, cert_6737)]⟩
def cert_53899 : Cert := ⟨53899, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (691, 1, cert_691)]⟩
def cert_53917 : Cert := ⟨53917, 2, [(2, 2, cert_2), (3, 1, cert_3), (4493, 1, cert_4493)]⟩
def cert_53923 : Cert := ⟨53923, 5, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (19, 1, cert_19), (43, 1, cert_43)]⟩
def cert_53927 : Cert := ⟨53927, 5, [(2, 1, cert_2), (59, 1, cert_59), (457, 1, cert_457)]⟩
def cert_53939 : Cert := ⟨53939, 2, [(2, 1, cert_2), (149, 1, cert_149), (181, 1, cert_181)]⟩
def cert_53951 : Cert := ⟨53951, 7, [(2, 1, cert_2), (5, 2, cert_5), (13, 1, cert_13), (83, 1, cert_83)]⟩
def cert_53959 : Cert := ⟨53959, 3, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (23, 2, cert_23)]⟩
def cert_53987 : Cert := ⟨53987, 2, [(2, 1, cert_2), (26993, 1, cert_26993)]⟩
def cert_53993 : Cert := ⟨53993, 3, [(2, 3, cert_2), (17, 1, cert_17), (397, 1, cert_397)]⟩
def cert_54011 : Cert := ⟨54011, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (491, 1, cert_491)]⟩
def cert_54013 : Cert := ⟨54013, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (643, 1, cert_643)]⟩
def cert_54037 : Cert := ⟨54037, 2, [(2, 2, cert_2), (3, 2, cert_3), (19, 1, cert_19), (79, 1, cert_79)]⟩
def cert_54049 : Cert := ⟨54049, 11, [(2, 5, cert_2), (3, 1, cert_3), (563, 1, cert_563)]⟩
def cert_54059 : Cert := ⟨54059, 2, [(2, 1, cert_2), (151, 1, cert_151), (179, 1, cert_179)]⟩
def cert_54083 : Cert := ⟨54083, 2, [(2, 1, cert_2), (7, 1, cert_7), (3863, 1, cert_3863)]⟩
def cert_54091 : Cert := ⟨54091, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (601, 1, cert_601)]⟩
def cert_54101 : Cert := ⟨54101, 3, [(2, 2, cert_2), (5, 2, cert_5), (541, 1, cert_541)]⟩
def cert_54121 : Cert := ⟨54121, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (41, 1, cert_41)]⟩
def cert_54133 : Cert := ⟨54133, 5, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (347, 1, cert_347)]⟩
def cert_54139 : Cert := ⟨54139, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1289, 1, cert_1289)]⟩
def cert_54151 : Cert := ⟨54151, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (19, 2, cert_19)]⟩
def cert_54163 : Cert := ⟨54163, 2, [(2, 1, cert_2), (3, 3, cert_3), (17, 1, cert_17), (59, 1, cert_59)]⟩
def cert_54167 : Cert := ⟨54167, 5, [(2, 1, cert_2), (7, 1, cert_7), (53, 1, cert_53), (73, 1, cert_73)]⟩
def cert_54181 : Cert := ⟨54181, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (43, 1, cert_43)]⟩
def cert_54193 : Cert := ⟨54193, 10, [(2, 4, cert_2), (3, 1, cert_3), (1129, 1, cert_1129)]⟩
def cert_54217 : Cert := ⟨54217, 5, [(2, 3, cert_2), (3, 3, cert_3), (251, 1, cert_251)]⟩
def cert_54251 : Cert := ⟨54251, 2, [(2, 1, cert_2), (5, 3, cert_5), (7, 1, cert_7), (31, 1, cert_31)]⟩
def cert_54277 : Cert := ⟨54277, 5, [(2, 2, cert_2), (3, 1, cert_3), (4523, 1, cert_4523)]⟩
def cert_54287 : Cert := ⟨54287, 5, [(2, 1, cert_2), (27143, 1, cert_27143)]⟩
def cert_54293 : Cert := ⟨54293, 2, [(2, 2, cert_2), (7, 2, cert_7), (277, 1, cert_277)]⟩
def cert_54311 : Cert := ⟨54311, 11, [(2, 1, cert_2), (5, 1, cert_5), (5431, 1, cert_5431)]⟩
def cert_54319 : Cert := ⟨54319, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (823, 1, cert_823)]⟩
def cert_54323 : Cert := ⟨54323, 2, [(2, 1, cert_2), (157, 1, cert_157), (173, 1, cert_173)]⟩
def cert_54331 : Cert := ⟨54331, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1811, 1, cert_1811)]⟩
def cert_54347 : Cert := ⟨54347, 2, [(2, 1, cert_2), (29, 1, cert_29), (937, 1, cert_937)]⟩
def cert_54361 : Cert := ⟨54361, 7, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (151, 1, cert_151)]⟩
def cert_54367 : Cert := ⟨54367, 5, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (17, 1, cert_17), (41, 1, cert_41)]⟩
def cert_54371 : Cert := ⟨54371, 6, [(2, 1, cert_2), (5, 1, cert_5), (5437, 1, cert_5437)]⟩
def cert_54401 : Cert := ⟨54401, 3, [(2, 7, cert_2), (5, 2, cert_5), (17, 1, cert_17)]⟩
def cert_54403 : Cert := ⟨54403, 2, [(2, 1, cert_2), (3, 1, cert_3), (9067, 1, cert_9067)]⟩
def cert_54409 : Cert := ⟨54409, 7, [(2, 3, cert_2), (3, 1, cert_3), (2267, 1, cert_2267)]⟩
def cert_54413 : Cert := ⟨54413, 2, [(2, 2, cert_2), (61, 1, cert_61), (223, 1, cert_223)]⟩
def cert_54421 : Cert := ⟨54421, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (907, 1, cert_907)]⟩
def cert_54437 : Cert := ⟨54437, 2, [(2, 2, cert_2), (31, 1, cert_31), (439, 1, cert_439)]⟩
def cert_54443 : Cert := ⟨54443, 2, [(2, 1, cert_2), (163, 1, cert_163), (167, 1, cert_167)]⟩
def cert_54449 : Cert := ⟨54449, 3, [(2, 4, cert_2), (41, 1, cert_41), (83, 1, cert_83)]⟩
def cert_54469 : Cert := ⟨54469, 2, [(2, 2, cert_2), (3, 2, cert_3), (17, 1, cert_17), (89, 1, cert_89)]⟩
def cert_54493 : Cert := ⟨54493, 2, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (239, 1, cert_239)]⟩
def cert_54497 : Cert := ⟨54497, 3, [(2, 5, cert_2), (13, 1, cert_13), (131, 1, cert_131)]⟩
def cert_54499 : Cert := ⟨54499, 3, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (293, 1, cert_293)]⟩
def cert_54517 : Cert := ⟨54517, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (59, 1, cert_59)]⟩
def cert_54521 : Cert := ⟨54521, 3, [(2, 3, cert_2), (5, 1, cert_5), (29, 1, cert_29), (47, 1, cert_47)]⟩
def cert_54539 : Cert := ⟨54539, 2, [(2, 1, cert_2), (11, 1, cert_11), (37, 1, cert_37), (67, 1, cert_67)]⟩
def cert_54541 : Cert := ⟨54541, 2, [(2, 2, cert_2), (3, 3, cert_3), (5, 1, cert_5), (101, 1, cert_101)]⟩
def cert_54547 : Cert := ⟨54547, 3, [(2, 1, cert_2), (3, 1, cert_3), (9091, 1, cert_9091)]⟩
def cert_54559 : Cert := ⟨54559, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (433, 1, cert_433)]⟩
def cert_54563 : Cert := ⟨54563, 2, [(2, 1, cert_2), (27281, 1, cert_27281)]⟩
def cert_54577 : Cert := ⟨54577, 5, [(2, 4, cert_2), (3, 2, cert_3), (379, 1, cert_379)]⟩
def cert_54581 : Cert := ⟨54581, 10, [(2, 2, cert_2), (5, 1, cert_5), (2729, 1, cert_2729)]⟩
def cert_54601 : Cert := ⟨54601, 22, [(2, 3, cert_2), (3, 1, cert_3), (5, 2, cert_5), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_54617 : Cert := ⟨54617, 3, [(2, 3, cert_2), (6827, 1, cert_6827)]⟩
def cert_54623 : Cert := ⟨54623, 5, [(2, 1, cert_2), (31, 1, cert_31), (881, 1, cert_881)]⟩
def cert_54629 : Cert := ⟨54629, 3, [(2, 2, cert_2), (7, 1, cert_7), (1951, 1, cert_1951)]⟩
def cert_54631 : Cert := ⟨54631, 6, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (607, 1, cert_607)]⟩
def cert_54647 : Cert := ⟨54647, 5, [(2, 1, cert_2), (89, 1, cert_89), (307, 1, cert_307)]⟩
def cert_54667 : Cert := ⟨54667, 2, [(2, 1, cert_2), (3, 2, cert_3), (3037, 1, cert_3037)]⟩
def cert_54673 : Cert := ⟨54673, 5, [(2, 4, cert_2), (3, 1, cert_3), (17, 1, cert_17), (67, 1, cert_67)]⟩
def cert_54679 : Cert := ⟨54679, 7, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (701, 1, cert_701)]⟩
def cert_54709 : Cert := ⟨54709, 2, [(2, 2, cert_2), (3, 1, cert_3), (47, 1, cert_47), (97, 1, cert_97)]⟩
def cert_54713 : Cert := ⟨54713, 5, [(2, 3, cert_2), (7, 1, cert_7), (977, 1, cert_977)]⟩
def cert_54721 : Cert := ⟨54721, 11, [(2, 6, cert_2), (3, 2, cert_3), (5, 1, cert_5), (19, 1, cert_19)]⟩
def cert_54727 : Cert := ⟨54727, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1303, 1, cert_1303)]⟩
def cert_54751 : Cert := ⟨54751, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 3, cert_5), (73, 1, cert_73)]⟩
def cert_54767 : Cert := ⟨54767, 5, [(2, 1, cert_2), (139, 1, cert_139), (197, 1, cert_197)]⟩
def cert_54773 : Cert := ⟨54773, 2, [(2, 2, cert_2), (13693, 1, cert_13693)]⟩
def cert_54779 : Cert := ⟨54779, 2, [(2, 1, cert_2), (61, 1, cert_61), (449, 1, cert_449)]⟩
def cert_54787 : Cert := ⟨54787, 2, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (397, 1, cert_397)]⟩
def cert_54799 : Cert := ⟨54799, 3, [(2, 1, cert_2), (3, 1, cert_3), (9133, 1, cert_9133)]⟩
def cert_54829 : Cert := ⟨54829, 2, [(2, 2, cert_2), (3, 2, cert_3), (1523, 1, cert_1523)]⟩
def cert_54833 : Cert := ⟨54833, 3, [(2, 4, cert_2), (23, 1, cert_23), (149, 1, cert_149)]⟩
def cert_54851 : Cert := ⟨54851, 6, [(2, 1, cert_2), (5, 2, cert_5), (1097, 1, cert_1097)]⟩
def cert_54869 : Cert := ⟨54869, 2, [(2, 2, cert_2), (11, 1, cert_11), (29, 1, cert_29), (43, 1, cert_43)]⟩
def cert_54877 : Cert := ⟨54877, 2, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (269, 1, cert_269)]⟩
def cert_54881 : Cert := ⟨54881, 3, [(2, 5, cert_2), (5, 1, cert_5), (7, 3, cert_7)]⟩
def cert_54907 : Cert := ⟨54907, 2, [(2, 1, cert_2), (3, 1, cert_3), (9151, 1, cert_9151)]⟩
def cert_54917 : Cert := ⟨54917, 2, [(2, 2, cert_2), (13729, 1, cert_13729)]⟩
def cert_54941 : Cert := ⟨54941, 2, [(2, 2, cert_2), (5, 1, cert_5), (41, 1, cert_41), (67, 1, cert_67)]⟩
def cert_54949 : Cert := ⟨54949, 2, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (241, 1, cert_241)]⟩
def cert_54959 : Cert := ⟨54959, 7, [(2, 1, cert_2), (27479, 1, cert_27479)]⟩
def cert_54979 : Cert := ⟨54979, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_54983 : Cert := ⟨54983, 5, [(2, 1, cert_2), (37, 1, cert_37), (743, 1, cert_743)]⟩
def cert_55001 : Cert := ⟨55001, 3, [(2, 3, cert_2), (5, 4, cert_5), (11, 1, cert_11)]⟩
def cert_55009 : Cert := ⟨55009, 7, [(2, 5, cert_2), (3, 2, cert_3), (191, 1, cert_191)]⟩
def cert_55021 : Cert := ⟨55021, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (131, 1, cert_131)]⟩
def cert_55049 : Cert := ⟨55049, 6, [(2, 3, cert_2), (7, 1, cert_7), (983, 1, cert_983)]⟩
def cert_55057 : Cert := ⟨55057, 10, [(2, 4, cert_2), (3, 1, cert_3), (31, 1, cert_31), (37, 1, cert_37)]⟩
def cert_55061 : Cert := ⟨55061, 2, [(2, 2, cert_2), (5, 1, cert_5), (2753, 1, cert_2753)]⟩
def cert_55073 : Cert := ⟨55073, 3, [(2, 5, cert_2), (1721, 1, cert_1721)]⟩
def cert_55079 : Cert := ⟨55079, 13, [(2, 1, cert_2), (27539, 1, cert_27539)]⟩
def cert_55103 : Cert := ⟨55103, 5, [(2, 1, cert_2), (27551, 1, cert_27551)]⟩
def cert_55109 : Cert := ⟨55109, 2, [(2, 2, cert_2), (23, 1, cert_23), (599, 1, cert_599)]⟩
def cert_55117 : Cert := ⟨55117, 5, [(2, 2, cert_2), (3, 2, cert_3), (1531, 1, cert_1531)]⟩
def cert_55127 : Cert := ⟨55127, 5, [(2, 1, cert_2), (43, 1, cert_43), (641, 1, cert_641)]⟩
def cert_55147 : Cert := ⟨55147, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (101, 1, cert_101)]⟩
def cert_55163 : Cert := ⟨55163, 2, [(2, 1, cert_2), (27581, 1, cert_27581)]⟩
def cert_55171 : Cert := ⟨55171, 10, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (613, 1, cert_613)]⟩
def cert_55201 : Cert := ⟨55201, 7, [(2, 5, cert_2), (3, 1, cert_3), (5, 2, cert_5), (23, 1, cert_23)]⟩
def cert_55207 : Cert := ⟨55207, 5, [(2, 1, cert_2), (3, 2, cert_3), (3067, 1, cert_3067)]⟩
def cert_55213 : Cert := ⟨55213, 2, [(2, 2, cert_2), (3, 1, cert_3), (43, 1, cert_43), (107, 1, cert_107)]⟩
def cert_55217 : Cert := ⟨55217, 3, [(2, 4, cert_2), (7, 1, cert_7), (17, 1, cert_17), (29, 1, cert_29)]⟩
def cert_55219 : Cert := ⟨55219, 2, [(2, 1, cert_2), (3, 1, cert_3), (9203, 1, cert_9203)]⟩
def cert_55229 : Cert := ⟨55229, 2, [(2, 2, cert_2), (13807, 1, cert_13807)]⟩
def cert_55243 : Cert := ⟨55243, 2, [(2, 1, cert_2), (3, 4, cert_3), (11, 1, cert_11), (31, 1, cert_31)]⟩
def cert_55249 : Cert := ⟨55249, 11, [(2, 4, cert_2), (3, 1, cert_3), (1151, 1, cert_1151)]⟩
def cert_55259 : Cert := ⟨55259, 6, [(2, 1, cert_2), (7, 1, cert_7), (3947, 1, cert_3947)]⟩
def cert_55313 : Cert := ⟨55313, 3, [(2, 4, cert_2), (3457, 1, cert_3457)]⟩
def cert_55331 : Cert := ⟨55331, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (503, 1, cert_503)]⟩
def cert_55337 : Cert := ⟨55337, 3, [(2, 3, cert_2), (6917, 1, cert_6917)]⟩
def cert_55339 : Cert := ⟨55339, 2, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (401, 1, cert_401)]⟩
def cert_55343 : Cert := ⟨55343, 7, [(2, 1, cert_2), (7, 1, cert_7), (59, 1, cert_59), (67, 1, cert_67)]⟩
def cert_55351 : Cert := ⟨55351, 7, [(2, 1, cert_2), (3, 3, cert_3), (5, 2, cert_5), (41, 1, cert_41)]⟩
def cert_55373 : Cert := ⟨55373, 2, [(2, 2, cert_2), (109, 1, cert_109), (127, 1, cert_127)]⟩
def cert_55381 : Cert := ⟨55381, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (71, 1, cert_71)]⟩
def cert_55399 : Cert := ⟨55399, 6, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1319, 1, cert_1319)]⟩
def cert_55411 : Cert := ⟨55411, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1847, 1, cert_1847)]⟩
def cert_55439 : Cert := ⟨55439, 13, [(2, 1, cert_2), (53, 1, cert_53), (523, 1, cert_523)]⟩
def cert_55441 : Cert := ⟨55441, 38, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_55457 : Cert := ⟨55457, 3, [(2, 5, cert_2), (1733, 1, cert_1733)]⟩
def cert_55469 : Cert := ⟨55469, 2, [(2, 2, cert_2), (7, 2, cert_7), (283, 1, cert_283)]⟩
def cert_55487 : Cert := ⟨55487, 5, [(2, 1, cert_2), (27743, 1, cert_27743)]⟩
def cert_55501 : Cert := ⟨55501, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 3, cert_5), (37, 1, cert_37)]⟩
def cert_55511 : Cert := ⟨55511, 11, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13), (61, 1, cert_61)]⟩
def cert_55541 : Cert := ⟨55541, 2, [(2, 2, cert_2), (5, 1, cert_5), (2777, 1, cert_2777)]⟩
def cert_55547 : Cert := ⟨55547, 2, [(2, 1, cert_2), (27773, 1, cert_27773)]⟩
def cert_55579 : Cert := ⟨55579, 2, [(2, 1, cert_2), (3, 1, cert_3), (59, 1, cert_59), (157, 1, cert_157)]⟩
def cert_55589 : Cert := ⟨55589, 2, [(2, 2, cert_2), (13, 1, cert_13), (1069, 1, cert_1069)]⟩
def cert_55603 : Cert := ⟨55603, 2, [(2, 1, cert_2), (3, 2, cert_3), (3089, 1, cert_3089)]⟩
def cert_55609 : Cert := ⟨55609, 13, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (331, 1, cert_331)]⟩
def cert_55619 : Cert := ⟨55619, 2, [(2, 1, cert_2), (27809, 1, cert_27809)]⟩
def cert_55621 : Cert := ⟨55621, 2, [(2, 2, cert_2), (3, 3, cert_3), (5, 1, cert_5), (103, 1, cert_103)]⟩
def cert_55631 : Cert := ⟨55631, 7, [(2, 1, cert_2), (5, 1, cert_5), (5563, 1, cert_5563)]⟩
def cert_55633 : Cert := ⟨55633, 5, [(2, 4, cert_2), (3, 1, cert_3), (19, 1, cert_19), (61, 1, cert_61)]⟩
def cert_55639 : Cert := ⟨55639, 3, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (281, 1, cert_281)]⟩
def cert_55661 : Cert := ⟨55661, 2, [(2, 2, cert_2), (5, 1, cert_5), (11, 2, cert_11), (23, 1, cert_23)]⟩
def cert_55663 : Cert := ⟨55663, 3, [(2, 1, cert_2), (3, 1, cert_3), (9277, 1, cert_9277)]⟩
def cert_55667 : Cert := ⟨55667, 2, [(2, 1, cert_2), (13, 1, cert_13), (2141, 1, cert_2141)]⟩
def cert_55673 : Cert := ⟨55673, 3, [(2, 3, cert_2), (6959, 1, cert_6959)]⟩
def cert_55681 : Cert := ⟨55681, 11, [(2, 7, cert_2), (3, 1, cert_3), (5, 1, cert_5), (29, 1, cert_29)]⟩
def cert_55697 : Cert := ⟨55697, 3, [(2, 4, cert_2), (59, 2, cert_59)]⟩
def cert_55711 : Cert := ⟨55711, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (619, 1, cert_619)]⟩
def cert_55717 : Cert := ⟨55717, 2, [(2, 2, cert_2), (3, 1, cert_3), (4643, 1, cert_4643)]⟩
def cert_55721 : Cert := ⟨55721, 3, [(2, 3, cert_2), (5, 1, cert_5), (7, 1, cert_7), (199, 1, cert_199)]⟩
def cert_55733 : Cert := ⟨55733, 2, [(2, 2, cert_2), (13933, 1, cert_13933)]⟩
def cert_55763 : Cert := ⟨55763, 2, [(2, 1, cert_2), (7, 2, cert_7), (569, 1, cert_569)]⟩
def cert_55787 : Cert := ⟨55787, 2, [(2, 1, cert_2), (27893, 1, cert_27893)]⟩
def cert_55793 : Cert := ⟨55793, 3, [(2, 4, cert_2), (11, 1, cert_11), (317, 1, cert_317)]⟩
def cert_55799 : Cert := ⟨55799, 7, [(2, 1, cert_2), (23, 1, cert_23), (1213, 1, cert_1213)]⟩
def cert_55807 : Cert := ⟨55807, 3, [(2, 1, cert_2), (3, 1, cert_3), (71, 1, cert_71), (131, 1, cert_131)]⟩
def cert_55813 : Cert := ⟨55813, 2, [(2, 2, cert_2), (3, 1, cert_3), (4651, 1, cert_4651)]⟩
def cert_55819 : Cert := ⟨55819, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (443, 1, cert_443)]⟩
def cert_55823 : Cert := ⟨55823, 5, [(2, 1, cert_2), (13, 1, cert_13), (19, 1, cert_19), (113, 1, cert_113)]⟩
def cert_55829 : Cert := ⟨55829, 2, [(2, 2, cert_2), (17, 1, cert_17), (821, 1, cert_821)]⟩
def cert_55843 : Cert := ⟨55843, 2, [(2, 1, cert_2), (3, 1, cert_3), (41, 1, cert_41), (227, 1, cert_227)]⟩
def cert_55849 : Cert := ⟨55849, 14, [(2, 3, cert_2), (3, 1, cert_3), (13, 1, cert_13), (179, 1, cert_179)]⟩
def cert_55871 : Cert := ⟨55871, 7, [(2, 1, cert_2), (5, 1, cert_5), (37, 1, cert_37), (151, 1, cert_151)]⟩
def cert_55889 : Cert := ⟨55889, 3, [(2, 4, cert_2), (7, 1, cert_7), (499, 1, cert_499)]⟩
def cert_55897 : Cert := ⟨55897, 5, [(2, 3, cert_2), (3, 1, cert_3), (17, 1, cert_17), (137, 1, cert_137)]⟩
def cert_55901 : Cert := ⟨55901, 2, [(2, 2, cert_2), (5, 2, cert_5), (13, 1, cert_13), (43, 1, cert_43)]⟩
def cert_55903 : Cert := ⟨55903, 11, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 3, cert_11)]⟩
def cert_55921 : Cert := ⟨55921, 21, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (233, 1, cert_233)]⟩
def cert_55927 : Cert := ⟨55927, 3, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (239, 1, cert_239)]⟩
def cert_55931 : Cert := ⟨55931, 6, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (17, 1, cert_17), (47, 1, cert_47)]⟩
def cert_55933 : Cert := ⟨55933, 2, [(2, 2, cert_2), (3, 1, cert_3), (59, 1, cert_59), (79, 1, cert_79)]⟩
def cert_55967 : Cert := ⟨55967, 5, [(2, 1, cert_2), (27983, 1, cert_27983)]⟩
def cert_56003 : Cert := ⟨56003, 2, [(2, 1, cert_2), (28001, 1, cert_28001)]⟩
def cert_56009 : Cert := ⟨56009, 3, [(2, 3, cert_2), (7001, 1, cert_7001)]⟩
def cert_56039 : Cert := ⟨56039, 7, [(2, 1, cert_2), (28019, 1, cert_28019)]⟩
def cert_56041 : Cert := ⟨56041, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (467, 1, cert_467)]⟩
def cert_56053 : Cert := ⟨56053, 2, [(2, 2, cert_2), (3, 4, cert_3), (173, 1, cert_173)]⟩
def cert_56081 : Cert := ⟨56081, 3, [(2, 4, cert_2), (5, 1, cert_5), (701, 1, cert_701)]⟩
def cert_56087 : Cert := ⟨56087, 5, [(2, 1, cert_2), (29, 1, cert_29), (967, 1, cert_967)]⟩
def cert_56093 : Cert := ⟨56093, 2, [(2, 2, cert_2), (37, 1, cert_37), (379, 1, cert_379)]⟩
def cert_56099 : Cert := ⟨56099, 2, [(2, 1, cert_2), (7, 1, cert_7), (4007, 1, cert_4007)]⟩
def cert_56101 : Cert := ⟨56101, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_56113 : Cert := ⟨56113, 5, [(2, 4, cert_2), (3, 1, cert_3), (7, 1, cert_7), (167, 1, cert_167)]⟩
def cert_56123 : Cert := ⟨56123, 2, [(2, 1, cert_2), (11, 1, cert_11), (2551, 1, cert_2551)]⟩
def cert_56131 : Cert := ⟨56131, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1871, 1, cert_1871)]⟩
def cert_56149 : Cert := ⟨56149, 6, [(2, 2, cert_2), (3, 1, cert_3), (4679, 1, cert_4679)]⟩
def cert_56167 : Cert := ⟨56167, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (23, 1, cert_23), (37, 1, cert_37)]⟩
def cert_56171 : Cert := ⟨56171, 2, [(2, 1, cert_2), (5, 1, cert_5), (41, 1, cert_41), (137, 1, cert_137)]⟩
def cert_56179 : Cert := ⟨56179, 3, [(2, 1, cert_2), (3, 2, cert_3), (3121, 1, cert_3121)]⟩
def cert_56197 : Cert := ⟨56197, 13, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (223, 1, cert_223)]⟩
def cert_56207 : Cert := ⟨56207, 5, [(2, 1, cert_2), (157, 1, cert_157), (179, 1, cert_179)]⟩
def cert_56209 : Cert := ⟨56209, 7, [(2, 4, cert_2), (3, 1, cert_3), (1171, 1, cert_1171)]⟩
def cert_56237 : Cert := ⟨56237, 2, [(2, 2, cert_2), (17, 1, cert_17), (827, 1, cert_827)]⟩
def cert_56239 : Cert := ⟨56239, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (103, 1, cert_103)]⟩
def cert_56249 : Cert := ⟨56249, 3, [(2, 3, cert_2), (79, 1, cert_79), (89, 1, cert_89)]⟩
def cert_56263 : Cert := ⟨56263, 3, [(2, 1, cert_2), (3, 1, cert_3), (9377, 1, cert_9377)]⟩
def cert_56267 : Cert := ⟨56267, 2, [(2, 1, cert_2), (7, 1, cert_7), (4019, 1, cert_4019)]⟩
def cert_56269 : Cert := ⟨56269, 2, [(2, 2, cert_2), (3, 3, cert_3), (521, 1, cert_521)]⟩
def cert_56299 : Cert := ⟨56299, 10, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (853, 1, cert_853)]⟩
def cert_56311 : Cert := ⟨56311, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1877, 1, cert_1877)]⟩
def cert_56333 : Cert := ⟨56333, 2, [(2, 2, cert_2), (14083, 1, cert_14083)]⟩
def cert_56369 : Cert := ⟨56369, 3, [(2, 4, cert_2), (13, 1, cert_13), (271, 1, cert_271)]⟩
def cert_56377 : Cert := ⟨56377, 5, [(2, 3, cert_2), (3, 5, cert_3), (29, 1, cert_29)]⟩
def cert_56383 : Cert := ⟨56383, 3, [(2, 1, cert_2), (3, 1, cert_3), (9397, 1, cert_9397)]⟩
def cert_56393 : Cert := ⟨56393, 3, [(2, 3, cert_2), (7, 1, cert_7), (19, 1, cert_19), (53, 1, cert_53)]⟩
def cert_56401 : Cert := ⟨56401, 13, [(2, 4, cert_2), (3, 1, cert_3), (5, 2, cert_5), (47, 1, cert_47)]⟩
def cert_56417 : Cert := ⟨56417, 3, [(2, 5, cert_2), (41, 1, cert_41), (43, 1, cert_43)]⟩
def cert_56437 : Cert := ⟨56437, 2, [(2, 2, cert_2), (3, 1, cert_3), (4703, 1, cert_4703)]⟩
def cert_56443 : Cert := ⟨56443, 5, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (409, 1, cert_409)]⟩
def cert_56453 : Cert := ⟨56453, 2, [(2, 2, cert_2), (11, 1, cert_11), (1283, 1, cert_1283)]⟩
def cert_56467 : Cert := ⟨56467, 2, [(2, 1, cert_2), (3, 2, cert_3), (3137, 1, cert_3137)]⟩
def cert_56473 : Cert := ⟨56473, 5, [(2, 3, cert_2), (3, 1, cert_3), (13, 1, cert_13), (181, 1, cert_181)]⟩
def cert_56477 : Cert := ⟨56477, 2, [(2, 2, cert_2), (7, 1, cert_7), (2017, 1, cert_2017)]⟩
def cert_56479 : Cert := ⟨56479, 6, [(2, 1, cert_2), (3, 1, cert_3), (9413, 1, cert_9413)]⟩
def cert_56501 : Cert := ⟨56501, 3, [(2, 2, cert_2), (5, 3, cert_5), (113, 1, cert_113)]⟩
def cert_56503 : Cert := ⟨56503, 3, [(2, 1, cert_2), (3, 2, cert_3), (43, 1, cert_43), (73, 1, cert_73)]⟩
def cert_56509 : Cert := ⟨56509, 2, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (277, 1, cert_277)]⟩
def cert_56519 : Cert := ⟨56519, 13, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (367, 1, cert_367)]⟩
def cert_56531 : Cert := ⟨56531, 2, [(2, 1, cert_2), (5, 1, cert_5), (5653, 1, cert_5653)]⟩
def cert_56533 : Cert := ⟨56533, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (673, 1, cert_673)]⟩
def cert_56543 : Cert := ⟨56543, 5, [(2, 1, cert_2), (17, 1, cert_17), (1663, 1, cert_1663)]⟩
def cert_56569 : Cert := ⟨56569, 11, [(2, 3, cert_2), (3, 1, cert_3), (2357, 1, cert_2357)]⟩
def cert_56591 : Cert := ⟨56591, 19, [(2, 1, cert_2), (5, 1, cert_5), (5659, 1, cert_5659)]⟩
def cert_56597 : Cert := ⟨56597, 2, [(2, 2, cert_2), (14149, 1, cert_14149)]⟩
def cert_56611 : Cert := ⟨56611, 26, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (17, 1, cert_17), (37, 1, cert_37)]⟩
def cert_56633 : Cert := ⟨56633, 3, [(2, 3, cert_2), (7079, 1, cert_7079)]⟩
def cert_56659 : Cert := ⟨56659, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 1, cert_19), (71, 1, cert_71)]⟩
def cert_56663 : Cert := ⟨56663, 5, [(2, 1, cert_2), (41, 1, cert_41), (691, 1, cert_691)]⟩
def cert_56671 : Cert := ⟨56671, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1889, 1, cert_1889)]⟩
def cert_56681 : Cert := ⟨56681, 3, [(2, 3, cert_2), (5, 1, cert_5), (13, 1, cert_13), (109, 1, cert_109)]⟩
def cert_56687 : Cert := ⟨56687, 5, [(2, 1, cert_2), (7, 1, cert_7), (4049, 1, cert_4049)]⟩
def cert_56701 : Cert := ⟨56701, 2, [(2, 2, cert_2), (3, 4, cert_3), (5, 2, cert_5), (7, 1, cert_7)]⟩
def cert_56711 : Cert := ⟨56711, 7, [(2, 1, cert_2), (5, 1, cert_5), (53, 1, cert_53), (107, 1, cert_107)]⟩
def cert_56713 : Cert := ⟨56713, 5, [(2, 3, cert_2), (3, 1, cert_3), (17, 1, cert_17), (139, 1, cert_139)]⟩
def cert_56731 : Cert := ⟨56731, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (31, 1, cert_31), (61, 1, cert_61)]⟩
def cert_56747 : Cert := ⟨56747, 2, [(2, 1, cert_2), (17, 1, cert_17), (1669, 1, cert_1669)]⟩
def cert_56767 : Cert := ⟨56767, 3, [(2, 1, cert_2), (3, 1, cert_3), (9461, 1, cert_9461)]⟩
def cert_56773 : Cert := ⟨56773, 2, [(2, 2, cert_2), (3, 2, cert_3), (19, 1, cert_19), (83, 1, cert_83)]⟩
def cert_56779 : Cert := ⟨56779, 2, [(2, 1, cert_2), (3, 1, cert_3), (9463, 1, cert_9463)]⟩
def cert_56783 : Cert := ⟨56783, 5, [(2, 1, cert_2), (11, 1, cert_11), (29, 1, cert_29), (89, 1, cert_89)]⟩
def cert_56807 : Cert := ⟨56807, 5, [(2, 1, cert_2), (28403, 1, cert_28403)]⟩
def cert_56809 : Cert := ⟨56809, 17, [(2, 3, cert_2), (3, 3, cert_3), (263, 1, cert_263)]⟩
def cert_56813 : Cert := ⟨56813, 3, [(2, 2, cert_2), (7, 1, cert_7), (2029, 1, cert_2029)]⟩
def cert_56821 : Cert := ⟨56821, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (947, 1, cert_947)]⟩
def cert_56827 : Cert := ⟨56827, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (11, 1, cert_11), (41, 1, cert_41)]⟩
def cert_56843 : Cert := ⟨56843, 2, [(2, 1, cert_2), (97, 1, cert_97), (293, 1, cert_293)]⟩
def cert_56873 : Cert := ⟨56873, 3, [(2, 3, cert_2), (7109, 1, cert_7109)]⟩
def cert_56891 : Cert := ⟨56891, 2, [(2, 1, cert_2), (5, 1, cert_5), (5689, 1, cert_5689)]⟩
def cert_56893 : Cert := ⟨56893, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (431, 1, cert_431)]⟩
def cert_56897 : Cert := ⟨56897, 5, [(2, 6, cert_2), (7, 1, cert_7), (127, 1, cert_127)]⟩
def cert_56909 : Cert := ⟨56909, 2, [(2, 2, cert_2), (41, 1, cert_41), (347, 1, cert_347)]⟩
def cert_56911 : Cert := ⟨56911, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (271, 1, cert_271)]⟩
def cert_56921 : Cert := ⟨56921, 3, [(2, 3, cert_2), (5, 1, cert_5), (1423, 1, cert_1423)]⟩
def cert_56923 : Cert := ⟨56923, 3, [(2, 1, cert_2), (3, 1, cert_3), (53, 1, cert_53), (179, 1, cert_179)]⟩
def cert_56929 : Cert := ⟨56929, 14, [(2, 5, cert_2), (3, 1, cert_3), (593, 1, cert_593)]⟩
def cert_56941 : Cert := ⟨56941, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (73, 1, cert_73)]⟩
def cert_56951 : Cert := ⟨56951, 13, [(2, 1, cert_2), (5, 2, cert_5), (17, 1, cert_17), (67, 1, cert_67)]⟩
def cert_56957 : Cert := ⟨56957, 2, [(2, 2, cert_2), (29, 1, cert_29), (491, 1, cert_491)]⟩
def cert_56963 : Cert := ⟨56963, 2, [(2, 1, cert_2), (19, 1, cert_19), (1499, 1, cert_1499)]⟩
def cert_56983 : Cert := ⟨56983, 3, [(2, 1, cert_2), (3, 1, cert_3), (9497, 1, cert_9497)]⟩
def cert_56989 : Cert := ⟨56989, 6, [(2, 2, cert_2), (3, 2, cert_3), (1583, 1, cert_1583)]⟩
def cert_56993 : Cert := ⟨56993, 3, [(2, 5, cert_2), (13, 1, cert_13), (137, 1, cert_137)]⟩
def cert_56999 : Cert := ⟨56999, 13, [(2, 1, cert_2), (28499, 1, cert_28499)]⟩
def cert_57037 : Cert := ⟨57037, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 2, cert_7), (97, 1, cert_97)]⟩
def cert_57041 : Cert := ⟨57041, 11, [(2, 4, cert_2), (5, 1, cert_5), (23, 1, cert_23), (31, 1, cert_31)]⟩
def cert_57047 : Cert := ⟨57047, 7, [(2, 1, cert_2), (11, 1, cert_11), (2593, 1, cert_2593)]⟩
def cert_57059 : Cert := ⟨57059, 2, [(2, 1, cert_2), (47, 1, cert_47), (607, 1, cert_607)]⟩
def cert_57097 : Cert := ⟨57097, 7, [(2, 3, cert_2), (3, 2, cert_3), (13, 1, cert_13), (61, 1, cert_61)]⟩
def cert_57107 : Cert := ⟨57107, 2, [(2, 1, cert_2), (7, 1, cert_7), (4079, 1, cert_4079)]⟩
def cert_57131 : Cert := ⟨57131, 2, [(2, 1, cert_2), (5, 1, cert_5), (29, 1, cert_29), (197, 1, cert_197)]⟩
def cert_57139 : Cert := ⟨57139, 2, [(2, 1, cert_2), (3, 1, cert_3), (89, 1, cert_89), (107, 1, cert_107)]⟩
def cert_57143 : Cert := ⟨57143, 5, [(2, 1, cert_2), (28571, 1, cert_28571)]⟩
def cert_57149 : Cert := ⟨57149, 2, [(2, 2, cert_2), (7, 1, cert_7), (13, 1, cert_13), (157, 1, cert_157)]⟩
def cert_57163 : Cert := ⟨57163, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1361, 1, cert_1361)]⟩
def cert_57179 : Cert := ⟨57179, 2, [(2, 1, cert_2), (11, 1, cert_11), (23, 1, cert_23), (113, 1, cert_113)]⟩
def cert_57191 : Cert := ⟨57191, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (19, 1, cert_19), (43, 1, cert_43)]⟩
def cert_57193 : Cert := ⟨57193, 5, [(2, 3, cert_2), (3, 1, cert_3), (2383, 1, cert_2383)]⟩
def cert_57203 : Cert := ⟨57203, 2, [(2, 1, cert_2), (37, 1, cert_37), (773, 1, cert_773)]⟩
def cert_57221 : Cert := ⟨57221, 2, [(2, 2, cert_2), (5, 1, cert_5), (2861, 1, cert_2861)]⟩
def cert_57241 : Cert := ⟨57241, 11, [(2, 3, cert_2), (3, 3, cert_3), (5, 1, cert_5), (53, 1, cert_53)]⟩
def cert_57251 : Cert := ⟨57251, 2, [(2, 1, cert_2), (5, 3, cert_5), (229, 1, cert_229)]⟩
def cert_57259 : Cert := ⟨57259, 2, [(2, 1, cert_2), (3, 2, cert_3), (3181, 1, cert_3181)]⟩
def cert_57269 : Cert := ⟨57269, 2, [(2, 2, cert_2), (103, 1, cert_103), (139, 1, cert_139)]⟩
def cert_57271 : Cert := ⟨57271, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (83, 1, cert_83)]⟩
def cert_57283 : Cert := ⟨57283, 2, [(2, 1, cert_2), (3, 1, cert_3), (9547, 1, cert_9547)]⟩
def cert_57287 : Cert := ⟨57287, 5, [(2, 1, cert_2), (28643, 1, cert_28643)]⟩
def cert_57329 : Cert := ⟨57329, 3, [(2, 4, cert_2), (3583, 1, cert_3583)]⟩
def cert_57347 : Cert := ⟨57347, 2, [(2, 1, cert_2), (53, 1, cert_53), (541, 1, cert_541)]⟩
def cert_57349 : Cert := ⟨57349, 2, [(2, 2, cert_2), (3, 5, cert_3), (59, 1, cert_59)]⟩
def cert_57367 : Cert := ⟨57367, 3, [(2, 1, cert_2), (3, 2, cert_3), (3187, 1, cert_3187)]⟩
def cert_57373 : Cert := ⟨57373, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (683, 1, cert_683)]⟩
def cert_57383 : Cert := ⟨57383, 5, [(2, 1, cert_2), (13, 1, cert_13), (2207, 1, cert_2207)]⟩
def cert_57389 : Cert := ⟨57389, 2, [(2, 2, cert_2), (14347, 1, cert_14347)]⟩
def cert_57397 : Cert := ⟨57397, 2, [(2, 2, cert_2), (3, 1, cert_3), (4783, 1, cert_4783)]⟩
def cert_57413 : Cert := ⟨57413, 2, [(2, 2, cert_2), (31, 1, cert_31), (463, 1, cert_463)]⟩
def cert_57427 : Cert := ⟨57427, 2, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (563, 1, cert_563)]⟩
def cert_57457 : Cert := ⟨57457, 5, [(2, 4, cert_2), (3, 3, cert_3), (7, 1, cert_7), (19, 1, cert_19)]⟩
def cert_57467 : Cert := ⟨57467, 2, [(2, 1, cert_2), (59, 1, cert_59), (487, 1, cert_487)]⟩
def cert_57487 : Cert := ⟨57487, 6, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (13, 1, cert_13), (67, 1, cert_67)]⟩
def cert_57493 : Cert := ⟨57493, 5, [(2, 2, cert_2), (3, 2, cert_3), (1597, 1, cert_1597)]⟩
def cert_57503 : Cert := ⟨57503, 5, [(2, 1, cert_2), (28751, 1, cert_28751)]⟩
def cert_57527 : Cert := ⟨57527, 5, [(2, 1, cert_2), (7, 2, cert_7), (587, 1, cert_587)]⟩
def cert_57529 : Cert := ⟨57529, 7, [(2, 3, cert_2), (3, 2, cert_3), (17, 1, cert_17), (47, 1, cert_47)]⟩
def cert_57557 : Cert := ⟨57557, 2, [(2, 2, cert_2), (14389, 1, cert_14389)]⟩
def cert_57559 : Cert := ⟨57559, 6, [(2, 1, cert_2), (3, 1, cert_3), (53, 1, cert_53), (181, 1, cert_181)]⟩
def cert_57571 : Cert := ⟨57571, 13, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 1, cert_19), (101, 1, cert_101)]⟩
def cert_57587 : Cert := ⟨57587, 2, [(2, 1, cert_2), (28793, 1, cert_28793)]⟩
def cert_57593 : Cert := ⟨57593, 3, [(2, 3, cert_2), (23, 1, cert_23), (313, 1, cert_313)]⟩
def cert_57601 : Cert := ⟨57601, 7, [(2, 8, cert_2), (3, 2, cert_3), (5, 2, cert_5)]⟩
def cert_57637 : Cert := ⟨57637, 2, [(2, 2, cert_2), (3, 2, cert_3), (1601, 1, cert_1601)]⟩
def cert_57641 : Cert := ⟨57641, 3, [(2, 3, cert_2), (5, 1, cert_5), (11, 1, cert_11), (131, 1, cert_131)]⟩
def cert_57649 : Cert := ⟨57649, 13, [(2, 4, cert_2), (3, 1, cert_3), (1201, 1, cert_1201)]⟩
def cert_57653 : Cert := ⟨57653, 2, [(2, 2, cert_2), (7, 1, cert_7), (29, 1, cert_29), (71, 1, cert_71)]⟩
def cert_57667 : Cert := ⟨57667, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1373, 1, cert_1373)]⟩
def cert_57679 : Cert := ⟨57679, 3, [(2, 1, cert_2), (3, 1, cert_3), (9613, 1, cert_9613)]⟩
def cert_57689 : Cert := ⟨57689, 3, [(2, 3, cert_2), (7211, 1, cert_7211)]⟩
def cert_57697 : Cert := ⟨57697, 5, [(2, 5, cert_2), (3, 1, cert_3), (601, 1, cert_601)]⟩
def cert_57709 : Cert := ⟨57709, 2, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (229, 1, cert_229)]⟩
def cert_57713 : Cert := ⟨57713, 3, [(2, 4, cert_2), (3607, 1, cert_3607)]⟩
def cert_57719 : Cert := ⟨57719, 7, [(2, 1, cert_2), (28859, 1, cert_28859)]⟩
def cert_57727 : Cert := ⟨57727, 3, [(2, 1, cert_2), (3, 3, cert_3), (1069, 1, cert_1069)]⟩
def cert_57737 : Cert := ⟨57737, 3, [(2, 3, cert_2), (7, 1, cert_7), (1031, 1, cert_1031)]⟩
def cert_57751 : Cert := ⟨57751, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 3, cert_5), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_57773 : Cert := ⟨57773, 3, [(2, 2, cert_2), (11, 1, cert_11), (13, 1, cert_13), (101, 1, cert_101)]⟩
def cert_57781 : Cert := ⟨57781, 6, [(2, 2, cert_2), (3, 3, cert_3), (5, 1, cert_5), (107, 1, cert_107)]⟩
def cert_57787 : Cert := ⟨57787, 2, [(2, 1, cert_2), (3, 1, cert_3), (9631, 1, cert_9631)]⟩
def cert_57791 : Cert := ⟨57791, 26, [(2, 1, cert_2), (5, 1, cert_5), (5779, 1, cert_5779)]⟩
def cert_57793 : Cert := ⟨57793, 5, [(2, 6, cert_2), (3, 1, cert_3), (7, 1, cert_7), (43, 1, cert_43)]⟩
def cert_57809 : Cert := ⟨57809, 3, [(2, 4, cert_2), (3613, 1, cert_3613)]⟩
def cert_57829 : Cert := ⟨57829, 10, [(2, 2, cert_2), (3, 1, cert_3), (61, 1, cert_61), (79, 1, cert_79)]⟩
def cert_57839 : Cert := ⟨57839, 11, [(2, 1, cert_2), (11, 2, cert_11), (239, 1, cert_239)]⟩
def cert_57847 : Cert := ⟨57847, 3, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (311, 1, cert_311)]⟩
def cert_57853 : Cert := ⟨57853, 5, [(2, 2, cert_2), (3, 2, cert_3), (1607, 1, cert_1607)]⟩
def cert_57881 : Cert := ⟨57881, 3, [(2, 3, cert_2), (5, 1, cert_5), (1447, 1, cert_1447)]⟩
def cert_57899 : Cert := ⟨57899, 2, [(2, 1, cert_2), (28949, 1, cert_28949)]⟩
def cert_57901 : Cert := ⟨57901, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (193, 1, cert_193)]⟩
def cert_57917 : Cert := ⟨57917, 2, [(2, 2, cert_2), (14479, 1, cert_14479)]⟩
def cert_57923 : Cert := ⟨57923, 2, [(2, 1, cert_2), (28961, 1, cert_28961)]⟩
def cert_57943 : Cert := ⟨57943, 5, [(2, 1, cert_2), (3, 3, cert_3), (29, 1, cert_29), (37, 1, cert_37)]⟩
def cert_57947 : Cert := ⟨57947, 5, [(2, 1, cert_2), (7, 1, cert_7), (4139, 1, cert_4139)]⟩
def cert_57973 : Cert := ⟨57973, 5, [(2, 2, cert_2), (3, 1, cert_3), (4831, 1, cert_4831)]⟩
def cert_57977 : Cert := ⟨57977, 3, [(2, 3, cert_2), (7247, 1, cert_7247)]⟩
def cert_57991 : Cert := ⟨57991, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1933, 1, cert_1933)]⟩
def cert_58013 : Cert := ⟨58013, 2, [(2, 2, cert_2), (14503, 1, cert_14503)]⟩
def cert_58027 : Cert := ⟨58027, 2, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (509, 1, cert_509)]⟩
def cert_58031 : Cert := ⟨58031, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (829, 1, cert_829)]⟩
def cert_58043 : Cert := ⟨58043, 2, [(2, 1, cert_2), (29021, 1, cert_29021)]⟩
def cert_58049 : Cert := ⟨58049, 3, [(2, 6, cert_2), (907, 1, cert_907)]⟩
def cert_58057 : Cert := ⟨58057, 7, [(2, 3, cert_2), (3, 1, cert_3), (41, 1, cert_41), (59, 1, cert_59)]⟩
def cert_58061 : Cert := ⟨58061, 3, [(2, 2, cert_2), (5, 1, cert_5), (2903, 1, cert_2903)]⟩
def cert_58067 : Cert := ⟨58067, 2, [(2, 1, cert_2), (29033, 1, cert_29033)]⟩
def cert_58073 : Cert := ⟨58073, 5, [(2, 3, cert_2), (7, 1, cert_7), (17, 1, cert_17), (61, 1, cert_61)]⟩
def cert_58109 : Cert := ⟨58109, 2, [(2, 2, cert_2), (73, 1, cert_73), (199, 1, cert_199)]⟩
def cert_58111 : Cert := ⟨58111, 12, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (149, 1, cert_149)]⟩
def cert_58129 : Cert := ⟨58129, 13, [(2, 4, cert_2), (3, 1, cert_3), (7, 1, cert_7), (173, 1, cert_173)]⟩
def cert_58147 : Cert := ⟨58147, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (881, 1, cert_881)]⟩
def cert_58151 : Cert := ⟨58151, 7, [(2, 1, cert_2), (5, 2, cert_5), (1163, 1, cert_1163)]⟩
def cert_58153 : Cert := ⟨58153, 10, [(2, 3, cert_2), (3, 1, cert_3), (2423, 1, cert_2423)]⟩
def cert_58169 : Cert := ⟨58169, 6, [(2, 3, cert_2), (11, 1, cert_11), (661, 1, cert_661)]⟩
def cert_58171 : Cert := ⟨58171, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (277, 1, cert_277)]⟩
def cert_58189 : Cert := ⟨58189, 6, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (373, 1, cert_373)]⟩
def cert_58193 : Cert := ⟨58193, 3, [(2, 4, cert_2), (3637, 1, cert_3637)]⟩
def cert_58207 : Cert := ⟨58207, 5, [(2, 1, cert_2), (3, 1, cert_3), (89, 1, cert_89), (109, 1, cert_109)]⟩
def cert_58211 : Cert := ⟨58211, 2, [(2, 1, cert_2), (5, 1, cert_5), (5821, 1, cert_5821)]⟩
def cert_58217 : Cert := ⟨58217, 3, [(2, 3, cert_2), (19, 1, cert_19), (383, 1, cert_383)]⟩
def cert_58231 : Cert := ⟨58231, 6, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (647, 1, cert_647)]⟩
def cert_58237 : Cert := ⟨58237, 15, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (211, 1, cert_211)]⟩
def cert_58243 : Cert := ⟨58243, 2, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (571, 1, cert_571)]⟩
def cert_58271 : Cert := ⟨58271, 11, [(2, 1, cert_2), (5, 1, cert_5), (5827, 1, cert_5827)]⟩
def cert_58309 : Cert := ⟨58309, 6, [(2, 2, cert_2), (3, 1, cert_3), (43, 1, cert_43), (113, 1, cert_113)]⟩
def cert_58313 : Cert := ⟨58313, 3, [(2, 3, cert_2), (37, 1, cert_37), (197, 1, cert_197)]⟩
def cert_58321 : Cert := ⟨58321, 11, [(2, 4, cert_2), (3, 6, cert_3), (5, 1, cert_5)]⟩
def cert_58337 : Cert := ⟨58337, 3, [(2, 5, cert_2), (1823, 1, cert_1823)]⟩
def cert_58363 : Cert := ⟨58363, 2, [(2, 1, cert_2), (3, 1, cert_3), (71, 1, cert_71), (137, 1, cert_137)]⟩
def cert_58369 : Cert := ⟨58369, 7, [(2, 10, cert_2), (3, 1, cert_3), (19, 1, cert_19)]⟩
def cert_58379 : Cert := ⟨58379, 2, [(2, 1, cert_2), (17, 2, cert_17), (101, 1, cert_101)]⟩
def cert_58391 : Cert := ⟨58391, 11, [(2, 1, cert_2), (5, 1, cert_5), (5839, 1, cert_5839)]⟩
def cert_58393 : Cert := ⟨58393, 5, [(2, 3, cert_2), (3, 2, cert_3), (811, 1, cert_811)]⟩
def cert_58403 : Cert := ⟨58403, 2, [(2, 1, cert_2), (29201, 1, cert_29201)]⟩
def cert_58417 : Cert := ⟨58417, 5, [(2, 4, cert_2), (3, 1, cert_3), (1217, 1, cert_1217)]⟩
def cert_58427 : Cert := ⟨58427, 2, [(2, 1, cert_2), (131, 1, cert_131), (223, 1, cert_223)]⟩
def cert_58439 : Cert := ⟨58439, 17, [(2, 1, cert_2), (61, 1, cert_61), (479, 1, cert_479)]⟩
def cert_58441 : Cert := ⟨58441, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (487, 1, cert_487)]⟩
def cert_58451 : Cert := ⟨58451, 10, [(2, 1, cert_2), (5, 2, cert_5), (7, 1, cert_7), (167, 1, cert_167)]⟩
def cert_58453 : Cert := ⟨58453, 2, [(2, 2, cert_2), (3, 1, cert_3), (4871, 1, cert_4871)]⟩
def cert_58477 : Cert := ⟨58477, 5, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (443, 1, cert_443)]⟩
def cert_58481 : Cert := ⟨58481, 6, [(2, 4, cert_2), (5, 1, cert_5), (17, 1, cert_17), (43, 1, cert_43)]⟩
def cert_58511 : Cert := ⟨58511, 13, [(2, 1, cert_2), (5, 1, cert_5), (5851, 1, cert_5851)]⟩
def cert_58537 : Cert := ⟨58537, 7, [(2, 3, cert_2), (3, 3, cert_3), (271, 1, cert_271)]⟩
def cert_58543 : Cert := ⟨58543, 6, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (887, 1, cert_887)]⟩
def cert_58549 : Cert := ⟨58549, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (17, 1, cert_17), (41, 1, cert_41)]⟩
def cert_58567 : Cert := ⟨58567, 6, [(2, 1, cert_2), (3, 1, cert_3), (43, 1, cert_43), (227, 1, cert_227)]⟩
def cert_58579 : Cert := ⟨58579, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (751, 1, cert_751)]⟩
def cert_58601 : Cert := ⟨58601, 3, [(2, 3, cert_2), (5, 2, cert_5), (293, 1, cert_293)]⟩
def cert_58603 : Cert := ⟨58603, 2, [(2, 1, cert_2), (3, 1, cert_3), (9767, 1, cert_9767)]⟩
def cert_58613 : Cert := ⟨58613, 2, [(2, 2, cert_2), (14653, 1, cert_14653)]⟩
def cert_58631 : Cert := ⟨58631, 19, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (13, 1, cert_13), (41, 1, cert_41)]⟩
def cert_58657 : Cert := ⟨58657, 5, [(2, 5, cert_2), (3, 1, cert_3), (13, 1, cert_13), (47, 1, cert_47)]⟩
def cert_58661 : Cert := ⟨58661, 2, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (419, 1, cert_419)]⟩
def cert_58679 : Cert := ⟨58679, 11, [(2, 1, cert_2), (29339, 1, cert_29339)]⟩
def cert_58687 : Cert := ⟨58687, 6, [(2, 1, cert_2), (3, 1, cert_3), (9781, 1, cert_9781)]⟩
def cert_58693 : Cert := ⟨58693, 2, [(2, 2, cert_2), (3, 1, cert_3), (67, 1, cert_67), (73, 1, cert_73)]⟩
def cert_58699 : Cert := ⟨58699, 2, [(2, 1, cert_2), (3, 3, cert_3), (1087, 1, cert_1087)]⟩
def cert_58711 : Cert := ⟨58711, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 1, cert_19), (103, 1, cert_103)]⟩
def cert_58727 : Cert := ⟨58727, 5, [(2, 1, cert_2), (29363, 1, cert_29363)]⟩
def cert_58733 : Cert := ⟨58733, 2, [(2, 2, cert_2), (14683, 1, cert_14683)]⟩
def cert_58757 : Cert := ⟨58757, 2, [(2, 2, cert_2), (37, 1, cert_37), (397, 1, cert_397)]⟩
def cert_58763 : Cert := ⟨58763, 2, [(2, 1, cert_2), (11, 1, cert_11), (2671, 1, cert_2671)]⟩
def cert_58771 : Cert := ⟨58771, 11, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (653, 1, cert_653)]⟩
def cert_58787 : Cert := ⟨58787, 2, [(2, 1, cert_2), (7, 1, cert_7), (13, 1, cert_13), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_58789 : Cert := ⟨58789, 2, [(2, 2, cert_2), (3, 2, cert_3), (23, 1, cert_23), (71, 1, cert_71)]⟩
def cert_58831 : Cert := ⟨58831, 11, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (37, 1, cert_37), (53, 1, cert_53)]⟩
def cert_58889 : Cert := ⟨58889, 3, [(2, 3, cert_2), (17, 1, cert_17), (433, 1, cert_433)]⟩
def cert_58901 : Cert := ⟨58901, 2, [(2, 2, cert_2), (5, 2, cert_5), (19, 1, cert_19), (31, 1, cert_31)]⟩
def cert_58907 : Cert := ⟨58907, 2, [(2, 1, cert_2), (29453, 1, cert_29453)]⟩
def cert_58909 : Cert := ⟨58909, 2, [(2, 2, cert_2), (3, 1, cert_3), (4909, 1, cert_4909)]⟩
def cert_58921 : Cert := ⟨58921, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (491, 1, cert_491)]⟩
def cert_58937 : Cert := ⟨58937, 3, [(2, 3, cert_2), (53, 1, cert_53), (139, 1, cert_139)]⟩
def cert_58943 : Cert := ⟨58943, 5, [(2, 1, cert_2), (13, 1, cert_13), (2267, 1, cert_2267)]⟩
def cert_58963 : Cert := ⟨58963, 3, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (317, 1, cert_317)]⟩
def cert_58967 : Cert := ⟨58967, 5, [(2, 1, cert_2), (29483, 1, cert_29483)]⟩
def cert_58979 : Cert := ⟨58979, 2, [(2, 1, cert_2), (37, 1, cert_37), (797, 1, cert_797)]⟩
def cert_58991 : Cert := ⟨58991, 7, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (347, 1, cert_347)]⟩
def cert_58997 : Cert := ⟨58997, 3, [(2, 2, cert_2), (7, 3, cert_7), (43, 1, cert_43)]⟩
def cert_59009 : Cert := ⟨59009, 3, [(2, 7, cert_2), (461, 1, cert_461)]⟩
def cert_59021 : Cert := ⟨59021, 2, [(2, 2, cert_2), (5, 1, cert_5), (13, 1, cert_13), (227, 1, cert_227)]⟩
def cert_59023 : Cert := ⟨59023, 5, [(2, 1, cert_2), (3, 3, cert_3), (1093, 1, cert_1093)]⟩
def cert_59029 : Cert := ⟨59029, 2, [(2, 2, cert_2), (3, 1, cert_3), (4919, 1, cert_4919)]⟩
def cert_59051 : Cert := ⟨59051, 10, [(2, 1, cert_2), (5, 2, cert_5), (1181, 1, cert_1181)]⟩
def cert_59053 : Cert := ⟨59053, 15, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 1, cert_19), (37, 1, cert_37)]⟩
def cert_59063 : Cert := ⟨59063, 5, [(2, 1, cert_2), (29531, 1, cert_29531)]⟩
def cert_59069 : Cert := ⟨59069, 2, [(2, 2, cert_2), (14767, 1, cert_14767)]⟩
def cert_59077 : Cert := ⟨59077, 5, [(2, 2, cert_2), (3, 3, cert_3), (547, 1, cert_547)]⟩
def cert_59083 : Cert := ⟨59083, 2, [(2, 1, cert_2), (3, 1, cert_3), (43, 1, cert_43), (229, 1, cert_229)]⟩
def cert_59093 : Cert := ⟨59093, 3, [(2, 2, cert_2), (11, 1, cert_11), (17, 1, cert_17), (79, 1, cert_79)]⟩
def cert_59107 : Cert := ⟨59107, 2, [(2, 1, cert_2), (3, 1, cert_3), (9851, 1, cert_9851)]⟩
def cert_59113 : Cert := ⟨59113, 7, [(2, 3, cert_2), (3, 2, cert_3), (821, 1, cert_821)]⟩
def cert_59119 : Cert := ⟨59119, 3, [(2, 1, cert_2), (3, 1, cert_3), (59, 1, cert_59), (167, 1, cert_167)]⟩
def cert_59123 : Cert := ⟨59123, 2, [(2, 1, cert_2), (7, 1, cert_7), (41, 1, cert_41), (103, 1, cert_103)]⟩
def cert_59141 : Cert := ⟨59141, 3, [(2, 2, cert_2), (5, 1, cert_5), (2957, 1, cert_2957)]⟩
def cert_59149 : Cert := ⟨59149, 2, [(2, 2, cert_2), (3, 2, cert_3), (31, 1, cert_31), (53, 1, cert_53)]⟩
def cert_59183 : Cert := ⟨59183, 5, [(2, 1, cert_2), (127, 1, cert_127), (233, 1, cert_233)]⟩
def cert_59207 : Cert := ⟨59207, 5, [(2, 1, cert_2), (7, 1, cert_7), (4229, 1, cert_4229)]⟩
def cert_59209 : Cert := ⟨59209, 11, [(2, 3, cert_2), (3, 1, cert_3), (2467, 1, cert_2467)]⟩
def cert_59219 : Cert := ⟨59219, 2, [(2, 1, cert_2), (29, 1, cert_29), (1021, 1, cert_1021)]⟩
def cert_59221 : Cert := ⟨59221, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (47, 1, cert_47)]⟩
def cert_59233 : Cert := ⟨59233, 5, [(2, 5, cert_2), (3, 1, cert_3), (617, 1, cert_617)]⟩
def cert_59239 : Cert := ⟨59239, 3, [(2, 1, cert_2), (3, 3, cert_3), (1097, 1, cert_1097)]⟩
def cert_59243 : Cert := ⟨59243, 2, [(2, 1, cert_2), (19, 1, cert_19), (1559, 1, cert_1559)]⟩
def cert_59263 : Cert := ⟨59263, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (17, 1, cert_17), (83, 1, cert_83)]⟩
def cert_59333 : Cert := ⟨59333, 2, [(2, 2, cert_2), (7, 1, cert_7), (13, 1, cert_13), (163, 1, cert_163)]⟩
def cert_59341 : Cert := ⟨59341, 14, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (43, 1, cert_43)]⟩
def cert_59351 : Cert := ⟨59351, 13, [(2, 1, cert_2), (5, 2, cert_5), (1187, 1, cert_1187)]⟩
def cert_59357 : Cert := ⟨59357, 2, [(2, 2, cert_2), (11, 1, cert_11), (19, 1, cert_19), (71, 1, cert_71)]⟩
def cert_59359 : Cert := ⟨59359, 6, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (761, 1, cert_761)]⟩
def cert_59369 : Cert := ⟨59369, 3, [(2, 3, cert_2), (41, 1, cert_41), (181, 1, cert_181)]⟩
def cert_59387 : Cert := ⟨59387, 2, [(2, 1, cert_2), (23, 1, cert_23), (1291, 1, cert_1291)]⟩
def cert_59393 : Cert := ⟨59393, 5, [(2, 11, cert_2), (29, 1, cert_29)]⟩
def cert_59399 : Cert := ⟨59399, 7, [(2, 1, cert_2), (17, 1, cert_17), (1747, 1, cert_1747)]⟩
def cert_59407 : Cert := ⟨59407, 3, [(2, 1, cert_2), (3, 1, cert_3), (9901, 1, cert_9901)]⟩
def cert_59417 : Cert := ⟨59417, 3, [(2, 3, cert_2), (7, 1, cert_7), (1061, 1, cert_1061)]⟩
def cert_59441 : Cert := ⟨59441, 3, [(2, 4, cert_2), (5, 1, cert_5), (743, 1, cert_743)]⟩
def cert_59443 : Cert := ⟨59443, 2, [(2, 1, cert_2), (3, 1, cert_3), (9907, 1, cert_9907)]⟩
def cert_59453 : Cert := ⟨59453, 2, [(2, 2, cert_2), (89, 1, cert_89), (167, 1, cert_167)]⟩
def cert_59467 : Cert := ⟨59467, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (17, 1, cert_17), (53, 1, cert_53)]⟩
def cert_59471 : Cert := ⟨59471, 11, [(2, 1, cert_2), (5, 1, cert_5), (19, 1, cert_19), (313, 1, cert_313)]⟩
def cert_59473 : Cert := ⟨59473, 10, [(2, 4, cert_2), (3, 2, cert_3), (7, 1, cert_7), (59, 1, cert_59)]⟩
def cert_59497 : Cert := ⟨59497, 15, [(2, 3, cert_2), (3, 1, cert_3), (37, 1, cert_37), (67, 1, cert_67)]⟩
def cert_59509 : Cert := ⟨59509, 10, [(2, 2, cert_2), (3, 3, cert_3), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_59513 : Cert := ⟨59513, 3, [(2, 3, cert_2), (43, 1, cert_43), (173, 1, cert_173)]⟩
def cert_59539 : Cert := ⟨59539, 2, [(2, 1, cert_2), (3, 1, cert_3), (9923, 1, cert_9923)]⟩
def cert_59557 : Cert := ⟨59557, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (709, 1, cert_709)]⟩
def cert_59561 : Cert := ⟨59561, 3, [(2, 3, cert_2), (5, 1, cert_5), (1489, 1, cert_1489)]⟩
def cert_59567 : Cert := ⟨59567, 5, [(2, 1, cert_2), (13, 1, cert_13), (29, 1, cert_29), (79, 1, cert_79)]⟩
def cert_59581 : Cert := ⟨59581, 6, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (331, 1, cert_331)]⟩
def cert_59611 : Cert := ⟨59611, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1987, 1, cert_1987)]⟩
def cert_59617 : Cert := ⟨59617, 7, [(2, 5, cert_2), (3, 4, cert_3), (23, 1, cert_23)]⟩
def cert_59621 : Cert := ⟨59621, 3, [(2, 2, cert_2), (5, 1, cert_5), (11, 1, cert_11), (271, 1, cert_271)]⟩
def cert_59627 : Cert := ⟨59627, 2, [(2, 1, cert_2), (7, 1, cert_7), (4259, 1, cert_4259)]⟩
def cert_59629 : Cert := ⟨59629, 2, [(2, 2, cert_2), (3, 1, cert_3), (4969, 1, cert_4969)]⟩
def cert_59651 : Cert := ⟨59651, 2, [(2, 1, cert_2), (5, 2, cert_5), (1193, 1, cert_1193)]⟩
def cert_59659 : Cert := ⟨59659, 3, [(2, 1, cert_2), (3, 1, cert_3), (61, 1, cert_61), (163, 1, cert_163)]⟩
def cert_59669 : Cert := ⟨59669, 2, [(2, 2, cert_2), (7, 1, cert_7), (2131, 1, cert_2131)]⟩
def cert_59671 : Cert := ⟨59671, 12, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_59693 : Cert := ⟨59693, 2, [(2, 2, cert_2), (14923, 1, cert_14923)]⟩
def cert_59699 : Cert := ⟨59699, 2, [(2, 1, cert_2), (19, 1, cert_19), (1571, 1, cert_1571)]⟩
def cert_59707 : Cert := ⟨59707, 3, [(2, 1, cert_2), (3, 2, cert_3), (31, 1, cert_31), (107, 1, cert_107)]⟩
def cert_59723 : Cert := ⟨59723, 2, [(2, 1, cert_2), (13, 1, cert_13), (2297, 1, cert_2297)]⟩
def cert_59729 : Cert := ⟨59729, 3, [(2, 4, cert_2), (3733, 1, cert_3733)]⟩
def cert_59743 : Cert := ⟨59743, 3, [(2, 1, cert_2), (3, 2, cert_3), (3319, 1, cert_3319)]⟩
def cert_59747 : Cert := ⟨59747, 2, [(2, 1, cert_2), (29873, 1, cert_29873)]⟩
def cert_59753 : Cert := ⟨59753, 5, [(2, 3, cert_2), (7, 1, cert_7), (11, 1, cert_11), (97, 1, cert_97)]⟩
def cert_59771 : Cert := ⟨59771, 2, [(2, 1, cert_2), (5, 1, cert_5), (43, 1, cert_43), (139, 1, cert_139)]⟩
def cert_59779 : Cert := ⟨59779, 10, [(2, 1, cert_2), (3, 6, cert_3), (41, 1, cert_41)]⟩
def cert_59791 : Cert := ⟨59791, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1993, 1, cert_1993)]⟩
def cert_59797 : Cert := ⟨59797, 2, [(2, 2, cert_2), (3, 2, cert_3), (11, 1, cert_11), (151, 1, cert_151)]⟩
def cert_59809 : Cert := ⟨59809, 17, [(2, 5, cert_2), (3, 1, cert_3), (7, 1, cert_7), (89, 1, cert_89)]⟩
def cert_59833 : Cert := ⟨59833, 5, [(2, 3, cert_2), (3, 3, cert_3), (277, 1, cert_277)]⟩
def cert_59863 : Cert := ⟨59863, 5, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (907, 1, cert_907)]⟩
def cert_59879 : Cert := ⟨59879, 14, [(2, 1, cert_2), (7, 2, cert_7), (13, 1, cert_13), (47, 1, cert_47)]⟩
def cert_59887 : Cert := ⟨59887, 3, [(2, 1, cert_2), (3, 3, cert_3), (1109, 1, cert_1109)]⟩
def cert_59921 : Cert := ⟨59921, 3, [(2, 4, cert_2), (5, 1, cert_5), (7, 1, cert_7), (107, 1, cert_107)]⟩
def cert_59929 : Cert := ⟨59929, 19, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (227, 1, cert_227)]⟩
def cert_59951 : Cert := ⟨59951, 11, [(2, 1, cert_2), (5, 2, cert_5), (11, 1, cert_11), (109, 1, cert_109)]⟩
def cert_59957 : Cert := ⟨59957, 2, [(2, 2, cert_2), (13, 1, cert_13), (1153, 1, cert_1153)]⟩
def cert_59971 : Cert := ⟨59971, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1999, 1, cert_1999)]⟩
def cert_59981 : Cert := ⟨59981, 2, [(2, 2, cert_2), (5, 1, cert_5), (2999, 1, cert_2999)]⟩
def cert_59999 : Cert := ⟨59999, 7, [(2, 1, cert_2), (131, 1, cert_131), (229, 1, cert_229)]⟩
def cert_60013 : Cert := ⟨60013, 6, [(2, 2, cert_2), (3, 2, cert_3), (1667, 1, cert_1667)]⟩
def cert_60017 : Cert := ⟨60017, 3, [(2, 4, cert_2), (11, 2, cert_11), (31, 1, cert_31)]⟩
def cert_60029 : Cert := ⟨60029, 2, [(2, 2, cert_2), (43, 1, cert_43), (349, 1, cert_349)]⟩
def cert_60037 : Cert := ⟨60037, 2, [(2, 2, cert_2), (3, 1, cert_3), (5003, 1, cert_5003)]⟩
def cert_60041 : Cert := ⟨60041, 3, [(2, 3, cert_2), (5, 1, cert_5), (19, 1, cert_19), (79, 1, cert_79)]⟩
def cert_60077 : Cert := ⟨60077, 2, [(2, 2, cert_2), (23, 1, cert_23), (653, 1, cert_653)]⟩
def cert_60083 : Cert := ⟨60083, 2, [(2, 1, cert_2), (11, 1, cert_11), (2731, 1, cert_2731)]⟩
def cert_60089 : Cert := ⟨60089, 3, [(2, 3, cert_2), (7, 1, cert_7), (29, 1, cert_29), (37, 1, cert_37)]⟩
def cert_60101 : Cert := ⟨60101, 3, [(2, 2, cert_2), (5, 2, cert_5), (601, 1, cert_601)]⟩
def cert_60103 : Cert := ⟨60103, 5, [(2, 1, cert_2), (3, 4, cert_3), (7, 1, cert_7), (53, 1, cert_53)]⟩
def cert_60127 : Cert := ⟨60127, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (911, 1, cert_911)]⟩
def cert_60133 : Cert := ⟨60133, 6, [(2, 2, cert_2), (3, 1, cert_3), (5011, 1, cert_5011)]⟩
def cert_60149 : Cert := ⟨60149, 2, [(2, 2, cert_2), (11, 1, cert_11), (1367, 1, cert_1367)]⟩
def cert_60161 : Cert := ⟨60161, 3, [(2, 8, cert_2), (5, 1, cert_5), (47, 1, cert_47)]⟩
def cert_60167 : Cert := ⟨60167, 5, [(2, 1, cert_2), (67, 1, cert_67), (449, 1, cert_449)]⟩
def cert_60169 : Cert := ⟨60169, 11, [(2, 3, cert_2), (3, 1, cert_3), (23, 1, cert_23), (109, 1, cert_109)]⟩
def cert_60209 : Cert := ⟨60209, 3, [(2, 4, cert_2), (53, 1, cert_53), (71, 1, cert_71)]⟩
def cert_60217 : Cert := ⟨60217, 5, [(2, 3, cert_2), (3, 1, cert_3), (13, 1, cert_13), (193, 1, cert_193)]⟩
def cert_60223 : Cert := ⟨60223, 3, [(2, 1, cert_2), (3, 1, cert_3), (10037, 1, cert_10037)]⟩
def cert_60257 : Cert := ⟨60257, 3, [(2, 5, cert_2), (7, 1, cert_7), (269, 1, cert_269)]⟩
def cert_60259 : Cert := ⟨60259, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 2, cert_11), (83, 1, cert_83)]⟩
def cert_60271 : Cert := ⟨60271, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 2, cert_7), (41, 1, cert_41)]⟩
def cert_60289 : Cert := ⟨60289, 7, [(2, 7, cert_2), (3, 1, cert_3), (157, 1, cert_157)]⟩
def cert_60293 : Cert := ⟨60293, 2, [(2, 2, cert_2), (15073, 1, cert_15073)]⟩
def cert_60317 : Cert := ⟨60317, 2, [(2, 2, cert_2), (17, 1, cert_17), (887, 1, cert_887)]⟩
def cert_60331 : Cert := ⟨60331, 12, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2011, 1, cert_2011)]⟩
def cert_60337 : Cert := ⟨60337, 5, [(2, 4, cert_2), (3, 2, cert_3), (419, 1, cert_419)]⟩
def cert_60343 : Cert := ⟨60343, 3, [(2, 1, cert_2), (3, 1, cert_3), (89, 1, cert_89), (113, 1, cert_113)]⟩
def cert_60353 : Cert := ⟨60353, 3, [(2, 6, cert_2), (23, 1, cert_23), (41, 1, cert_41)]⟩
def cert_60373 : Cert := ⟨60373, 2, [(2, 2, cert_2), (3, 3, cert_3), (13, 1, cert_13), (43, 1, cert_43)]⟩
def cert_60383 : Cert := ⟨60383, 5, [(2, 1, cert_2), (7, 1, cert_7), (19, 1, cert_19), (227, 1, cert_227)]⟩
def cert_60397 : Cert := ⟨60397, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (719, 1, cert_719)]⟩
def cert_60413 : Cert := ⟨60413, 2, [(2, 2, cert_2), (11, 1, cert_11), (1373, 1, cert_1373)]⟩
def cert_60427 : Cert := ⟨60427, 3, [(2, 1, cert_2), (3, 4, cert_3), (373, 1, cert_373)]⟩
def cert_60443 : Cert := ⟨60443, 2, [(2, 1, cert_2), (47, 1, cert_47), (643, 1, cert_643)]⟩
def cert_60449 : Cert := ⟨60449, 3, [(2, 5, cert_2), (1889, 1, cert_1889)]⟩
def cert_60457 : Cert := ⟨60457, 13, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (229, 1, cert_229)]⟩
def cert_60493 : Cert := ⟨60493, 2, [(2, 2, cert_2), (3, 1, cert_3), (71, 2, cert_71)]⟩
def cert_60509 : Cert := ⟨60509, 2, [(2, 2, cert_2), (7, 1, cert_7), (2161, 1, cert_2161)]⟩
def cert_60521 : Cert := ⟨60521, 3, [(2, 3, cert_2), (5, 1, cert_5), (17, 1, cert_17), (89, 1, cert_89)]⟩
def cert_60527 : Cert := ⟨60527, 5, [(2, 1, cert_2), (53, 1, cert_53), (571, 1, cert_571)]⟩
def cert_60539 : Cert := ⟨60539, 2, [(2, 1, cert_2), (30269, 1, cert_30269)]⟩
def cert_60589 : Cert := ⟨60589, 2, [(2, 2, cert_2), (3, 4, cert_3), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_60607 : Cert := ⟨60607, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (13, 1, cert_13), (37, 1, cert_37)]⟩
def cert_60611 : Cert := ⟨60611, 10, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_60623 : Cert := ⟨60623, 5, [(2, 1, cert_2), (17, 1, cert_17), (1783, 1, cert_1783)]⟩
def cert_60637 : Cert := ⟨60637, 2, [(2, 2, cert_2), (3, 1, cert_3), (31, 1, cert_31), (163, 1, cert_163)]⟩
def cert_60647 : Cert := ⟨60647, 5, [(2, 1, cert_2), (30323, 1, cert_30323)]⟩
def cert_60649 : Cert := ⟨60649, 11, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 2, cert_19)]⟩
def cert_60659 : Cert := ⟨60659, 2, [(2, 1, cert_2), (13, 1, cert_13), (2333, 1, cert_2333)]⟩
def cert_60661 : Cert := ⟨60661, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (337, 1, cert_337)]⟩
def cert_60679 : Cert := ⟨60679, 3, [(2, 1, cert_2), (3, 2, cert_3), (3371, 1, cert_3371)]⟩
def cert_60689 : Cert := ⟨60689, 3, [(2, 4, cert_2), (3793, 1, cert_3793)]⟩
def cert_60703 : Cert := ⟨60703, 3, [(2, 1, cert_2), (3, 1, cert_3), (67, 1, cert_67), (151, 1, cert_151)]⟩
def cert_60719 : Cert := ⟨60719, 7, [(2, 1, cert_2), (7, 1, cert_7), (4337, 1, cert_4337)]⟩
def cert_60727 : Cert := ⟨60727, 5, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (349, 1, cert_349)]⟩
def cert_60733 : Cert := ⟨60733, 2, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (241, 1, cert_241)]⟩
def cert_60737 : Cert := ⟨60737, 3, [(2, 6, cert_2), (13, 1, cert_13), (73, 1, cert_73)]⟩
def cert_60757 : Cert := ⟨60757, 2, [(2, 2, cert_2), (3, 1, cert_3), (61, 1, cert_61), (83, 1, cert_83)]⟩
def cert_60761 : Cert := ⟨60761, 6, [(2, 3, cert_2), (5, 1, cert_5), (7, 2, cert_7), (31, 1, cert_31)]⟩
def cert_60763 : Cert := ⟨60763, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (19, 1, cert_19), (41, 1, cert_41)]⟩
def cert_60773 : Cert := ⟨60773, 2, [(2, 2, cert_2), (15193, 1, cert_15193)]⟩
def cert_60779 : Cert := ⟨60779, 2, [(2, 1, cert_2), (30389, 1, cert_30389)]⟩
def cert_60793 : Cert := ⟨60793, 5, [(2, 3, cert_2), (3, 1, cert_3), (17, 1, cert_17), (149, 1, cert_149)]⟩
def cert_60811 : Cert := ⟨60811, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2027, 1, cert_2027)]⟩
def cert_60821 : Cert := ⟨60821, 2, [(2, 2, cert_2), (5, 1, cert_5), (3041, 1, cert_3041)]⟩
def cert_60859 : Cert := ⟨60859, 3, [(2, 1, cert_2), (3, 3, cert_3), (7, 2, cert_7), (23, 1, cert_23)]⟩
def cert_60869 : Cert := ⟨60869, 2, [(2, 2, cert_2), (15217, 1, cert_15217)]⟩
def cert_60889 : Cert := ⟨60889, 21, [(2, 3, cert_2), (3, 1, cert_3), (43, 1, cert_43), (59, 1, cert_59)]⟩
def cert_60901 : Cert := ⟨60901, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (7, 1, cert_7), (29, 1, cert_29)]⟩
def cert_60913 : Cert := ⟨60913, 5, [(2, 4, cert_2), (3, 4, cert_3), (47, 1, cert_47)]⟩
def cert_60917 : Cert := ⟨60917, 2, [(2, 2, cert_2), (97, 1, cert_97), (157, 1, cert_157)]⟩
def cert_60937 : Cert := ⟨60937, 10, [(2, 3, cert_2), (3, 1, cert_3), (2539, 1, cert_2539)]⟩
def cert_60943 : Cert := ⟨60943, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1451, 1, cert_1451)]⟩
def cert_60961 : Cert := ⟨60961, 7, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (127, 1, cert_127)]⟩
def cert_61001 : Cert := ⟨61001, 3, [(2, 3, cert_2), (5, 3, cert_5), (61, 1, cert_61)]⟩
def cert_61007 : Cert := ⟨61007, 5, [(2, 1, cert_2), (11, 1, cert_11), (47, 1, cert_47), (59, 1, cert_59)]⟩
def cert_61027 : Cert := ⟨61027, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1453, 1, cert_1453)]⟩
def cert_61031 : Cert := ⟨61031, 22, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (359, 1, cert_359)]⟩
def cert_61043 : Cert := ⟨61043, 2, [(2, 1, cert_2), (23, 1, cert_23), (1327, 1, cert_1327)]⟩
def cert_61051 : Cert := ⟨61051, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (11, 1, cert_11), (37, 1, cert_37)]⟩
def cert_61091 : Cert := ⟨61091, 2, [(2, 1, cert_2), (5, 1, cert_5), (41, 1, cert_41), (149, 1, cert_149)]⟩
def cert_61099 : Cert := ⟨61099, 2, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (599, 1, cert_599)]⟩
def cert_61121 : Cert := ⟨61121, 3, [(2, 6, cert_2), (5, 1, cert_5), (191, 1, cert_191)]⟩
def cert_61129 : Cert := ⟨61129, 7, [(2, 3, cert_2), (3, 3, cert_3), (283, 1, cert_283)]⟩
def cert_61141 : Cert := ⟨61141, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1019, 1, cert_1019)]⟩
def cert_61151 : Cert := ⟨61151, 31, [(2, 1, cert_2), (5, 2, cert_5), (1223, 1, cert_1223)]⟩
def cert_61153 : Cert := ⟨61153, 10, [(2, 5, cert_2), (3, 1, cert_3), (7, 2, cert_7), (13, 1, cert_13)]⟩
def cert_61169 : Cert := ⟨61169, 3, [(2, 4, cert_2), (3823, 1, cert_3823)]⟩
def cert_61211 : Cert := ⟨61211, 2, [(2, 1, cert_2), (5, 1, cert_5), (6121, 1, cert_6121)]⟩
def cert_61223 : Cert := ⟨61223, 5, [(2, 1, cert_2), (7, 1, cert_7), (4373, 1, cert_4373)]⟩
def cert_61253 : Cert := ⟨61253, 2, [(2, 2, cert_2), (15313, 1, cert_15313)]⟩
def cert_61283 : Cert := ⟨61283, 2, [(2, 1, cert_2), (13, 1, cert_13), (2357, 1, cert_2357)]⟩
def cert_61291 : Cert := ⟨61291, 3, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (227, 1, cert_227)]⟩
def cert_61297 : Cert := ⟨61297, 7, [(2, 4, cert_2), (3, 1, cert_3), (1277, 1, cert_1277)]⟩
def cert_61331 : Cert := ⟨61331, 2, [(2, 1, cert_2), (5, 1, cert_5), (6133, 1, cert_6133)]⟩
def cert_61333 : Cert := ⟨61333, 2, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (269, 1, cert_269)]⟩
def cert_61339 : Cert := ⟨61339, 2, [(2, 1, cert_2), (3, 1, cert_3), (10223, 1, cert_10223)]⟩
def cert_61343 : Cert := ⟨61343, 5, [(2, 1, cert_2), (30671, 1, cert_30671)]⟩
def cert_61357 : Cert := ⟨61357, 6, [(2, 2, cert_2), (3, 1, cert_3), (5113, 1, cert_5113)]⟩
def cert_61363 : Cert := ⟨61363, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (487, 1, cert_487)]⟩
def cert_61379 : Cert := ⟨61379, 2, [(2, 1, cert_2), (30689, 1, cert_30689)]⟩
def cert_61381 : Cert := ⟨61381, 6, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (11, 1, cert_11), (31, 1, cert_31)]⟩
def cert_61403 : Cert := ⟨61403, 2, [(2, 1, cert_2), (11, 1, cert_11), (2791, 1, cert_2791)]⟩
def cert_61409 : Cert := ⟨61409, 3, [(2, 5, cert_2), (19, 1, cert_19), (101, 1, cert_101)]⟩
def cert_61417 : Cert := ⟨61417, 5, [(2, 3, cert_2), (3, 2, cert_3), (853, 1, cert_853)]⟩
def cert_61441 : Cert := ⟨61441, 17, [(2, 12, cert_2), (3, 1, cert_3), (5, 1, cert_5)]⟩
def cert_61463 : Cert := ⟨61463, 5, [(2, 1, cert_2), (79, 1, cert_79), (389, 1, cert_389)]⟩
def cert_61469 : Cert := ⟨61469, 2, [(2, 2, cert_2), (11, 2, cert_11), (127, 1, cert_127)]⟩
def cert_61471 : Cert := ⟨61471, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (683, 1, cert_683)]⟩
def cert_61483 : Cert := ⟨61483, 2, [(2, 1, cert_2), (3, 1, cert_3), (10247, 1, cert_10247)]⟩
def cert_61487 : Cert := ⟨61487, 5, [(2, 1, cert_2), (71, 1, cert_71), (433, 1, cert_433)]⟩
def cert_61493 : Cert := ⟨61493, 2, [(2, 2, cert_2), (15373, 1, cert_15373)]⟩
def cert_61507 : Cert := ⟨61507, 2, [(2, 1, cert_2), (3, 3, cert_3), (17, 1, cert_17), (67, 1, cert_67)]⟩
def cert_61511 : Cert := ⟨61511, 7, [(2, 1, cert_2), (5, 1, cert_5), (6151, 1, cert_6151)]⟩
def cert_61519 : Cert := ⟨61519, 3, [(2, 1, cert_2), (3, 1, cert_3), (10253, 1, cert_10253)]⟩
def cert_61543 : Cert := ⟨61543, 3, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (263, 1, cert_263)]⟩
def cert_61547 : Cert := ⟨61547, 2, [(2, 1, cert_2), (30773, 1, cert_30773)]⟩
def cert_61553 : Cert := ⟨61553, 3, [(2, 4, cert_2), (3847, 1, cert_3847)]⟩
def cert_61561 : Cert := ⟨61561, 7, [(2, 3, cert_2), (3, 4, cert_3), (5, 1, cert_5), (19, 1, cert_19)]⟩
def cert_61583 : Cert := ⟨61583, 5, [(2, 1, cert_2), (41, 1, cert_41), (751, 1, cert_751)]⟩
def cert_61603 : Cert := ⟨61603, 2, [(2, 1, cert_2), (3, 1, cert_3), (10267, 1, cert_10267)]⟩
def cert_61609 : Cert := ⟨61609, 13, [(2, 3, cert_2), (3, 1, cert_3), (17, 1, cert_17), (151, 1, cert_151)]⟩
def cert_61613 : Cert := ⟨61613, 2, [(2, 2, cert_2), (73, 1, cert_73), (211, 1, cert_211)]⟩
def cert_61627 : Cert := ⟨61627, 3, [(2, 1, cert_2), (3, 1, cert_3), (10271, 1, cert_10271)]⟩
def cert_61631 : Cert := ⟨61631, 11, [(2, 1, cert_2), (5, 1, cert_5), (6163, 1, cert_6163)]⟩
def cert_61637 : Cert := ⟨61637, 2, [(2, 2, cert_2), (19, 1, cert_19), (811, 1, cert_811)]⟩
def cert_61643 : Cert := ⟨61643, 2, [(2, 1, cert_2), (7, 2, cert_7), (17, 1, cert_17), (37, 1, cert_37)]⟩
def cert_61651 : Cert := ⟨61651, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 2, cert_5), (137, 1, cert_137)]⟩
def cert_61667 : Cert := ⟨61667, 2, [(2, 1, cert_2), (11, 1, cert_11), (2803, 1, cert_2803)]⟩
def cert_61681 : Cert := ⟨61681, 29, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (257, 1, cert_257)]⟩
def cert_61687 : Cert := ⟨61687, 6, [(2, 1, cert_2), (3, 2, cert_3), (23, 1, cert_23), (149, 1, cert_149)]⟩
def cert_61703 : Cert := ⟨61703, 5, [(2, 1, cert_2), (30851, 1, cert_30851)]⟩
def cert_61717 : Cert := ⟨61717, 2, [(2, 2, cert_2), (3, 1, cert_3), (37, 1, cert_37), (139, 1, cert_139)]⟩
def cert_61723 : Cert := ⟨61723, 5, [(2, 1, cert_2), (3, 5, cert_3), (127, 1, cert_127)]⟩
def cert_61751 : Cert := ⟨61751, 7, [(2, 1, cert_2), (5, 3, cert_5), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_61757 : Cert := ⟨61757, 2, [(2, 2, cert_2), (15439, 1, cert_15439)]⟩
def cert_61781 : Cert := ⟨61781, 2, [(2, 2, cert_2), (5, 1, cert_5), (3089, 1, cert_3089)]⟩
def cert_61813 : Cert := ⟨61813, 2, [(2, 2, cert_2), (3, 2, cert_3), (17, 1, cert_17), (101, 1, cert_101)]⟩
def cert_61837 : Cert := ⟨61837, 6, [(2, 2, cert_2), (3, 1, cert_3), (5153, 1, cert_5153)]⟩
def cert_61843 : Cert := ⟨61843, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (937, 1, cert_937)]⟩
def cert_61861 : Cert := ⟨61861, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1031, 1, cert_1031)]⟩
def cert_61879 : Cert := ⟨61879, 3, [(2, 1, cert_2), (3, 1, cert_3), (10313, 1, cert_10313)]⟩
def cert_61909 : Cert := ⟨61909, 6, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (67, 1, cert_67)]⟩
def cert_61927 : Cert := ⟨61927, 3, [(2, 1, cert_2), (3, 1, cert_3), (10321, 1, cert_10321)]⟩
def cert_61933 : Cert := ⟨61933, 5, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (397, 1, cert_397)]⟩
def cert_61961 : Cert := ⟨61961, 3, [(2, 3, cert_2), (5, 1, cert_5), (1549, 1, cert_1549)]⟩
def cert_61967 : Cert := ⟨61967, 5, [(2, 1, cert_2), (30983, 1, cert_30983)]⟩
def cert_61979 : Cert := ⟨61979, 2, [(2, 1, cert_2), (7, 1, cert_7), (19, 1, cert_19), (233, 1, cert_233)]⟩
def cert_61981 : Cert := ⟨61981, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1033, 1, cert_1033)]⟩
def cert_61987 : Cert := ⟨61987, 2, [(2, 1, cert_2), (3, 1, cert_3), (10331, 1, cert_10331)]⟩
def cert_61991 : Cert := ⟨61991, 13, [(2, 1, cert_2), (5, 1, cert_5), (6199, 1, cert_6199)]⟩
def cert_62003 : Cert := ⟨62003, 2, [(2, 1, cert_2), (29, 1, cert_29), (1069, 1, cert_1069)]⟩
def cert_62011 : Cert := ⟨62011, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (13, 1, cert_13), (53, 1, cert_53)]⟩
def cert_62017 : Cert := ⟨62017, 10, [(2, 6, cert_2), (3, 1, cert_3), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_62039 : Cert := ⟨62039, 17, [(2, 1, cert_2), (31019, 1, cert_31019)]⟩
def cert_62047 : Cert := ⟨62047, 3, [(2, 1, cert_2), (3, 4, cert_3), (383, 1, cert_383)]⟩
def cert_62053 : Cert := ⟨62053, 2, [(2, 2, cert_2), (3, 1, cert_3), (5171, 1, cert_5171)]⟩
def cert_62057 : Cert := ⟨62057, 3, [(2, 3, cert_2), (7757, 1, cert_7757)]⟩
def cert_62071 : Cert := ⟨62071, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2069, 1, cert_2069)]⟩
def cert_62081 : Cert := ⟨62081, 6, [(2, 7, cert_2), (5, 1, cert_5), (97, 1, cert_97)]⟩
def cert_62099 : Cert := ⟨62099, 2, [(2, 1, cert_2), (61, 1, cert_61), (509, 1, cert_509)]⟩
def cert_62119 : Cert := ⟨62119, 7, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (17, 1, cert_17), (29, 1, cert_29)]⟩
def cert_62129 : Cert := ⟨62129, 3, [(2, 4, cert_2), (11, 1, cert_11), (353, 1, cert_353)]⟩
def cert_62131 : Cert := ⟨62131, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 1, cert_19), (109, 1, cert_109)]⟩
def cert_62137 : Cert := ⟨62137, 7, [(2, 3, cert_2), (3, 2, cert_3), (863, 1, cert_863)]⟩
def cert_62141 : Cert := ⟨62141, 2, [(2, 2, cert_2), (5, 1, cert_5), (13, 1, cert_13), (239, 1, cert_239)]⟩
def cert_62143 : Cert := ⟨62143, 3, [(2, 1, cert_2), (3, 1, cert_3), (10357, 1, cert_10357)]⟩
def cert_62171 : Cert := ⟨62171, 2, [(2, 1, cert_2), (5, 1, cert_5), (6217, 1, cert_6217)]⟩
def cert_62189 : Cert := ⟨62189, 2, [(2, 2, cert_2), (7, 1, cert_7), (2221, 1, cert_2221)]⟩
def cert_62191 : Cert := ⟨62191, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (691, 1, cert_691)]⟩
def cert_62201 : Cert := ⟨62201, 3, [(2, 3, cert_2), (5, 2, cert_5), (311, 1, cert_311)]⟩
def cert_62207 : Cert := ⟨62207, 5, [(2, 1, cert_2), (19, 1, cert_19), (1637, 1, cert_1637)]⟩
def cert_62213 : Cert := ⟨62213, 2, [(2, 2, cert_2), (103, 1, cert_103), (151, 1, cert_151)]⟩
def cert_62219 : Cert := ⟨62219, 2, [(2, 1, cert_2), (13, 1, cert_13), (2393, 1, cert_2393)]⟩
def cert_62233 : Cert := ⟨62233, 7, [(2, 3, cert_2), (3, 1, cert_3), (2593, 1, cert_2593)]⟩
def cert_62273 : Cert := ⟨62273, 3, [(2, 6, cert_2), (7, 1, cert_7), (139, 1, cert_139)]⟩
def cert_62297 : Cert := ⟨62297, 3, [(2, 3, cert_2), (13, 1, cert_13), (599, 1, cert_599)]⟩
def cert_62299 : Cert := ⟨62299, 2, [(2, 1, cert_2), (3, 2, cert_3), (3461, 1, cert_3461)]⟩
def cert_62303 : Cert := ⟨62303, 5, [(2, 1, cert_2), (31151, 1, cert_31151)]⟩
def cert_62311 : Cert := ⟨62311, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (31, 1, cert_31), (67, 1, cert_67)]⟩
def cert_62323 : Cert := ⟨62323, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (17, 1, cert_17), (47, 1, cert_47)]⟩
def cert_62327 : Cert := ⟨62327, 5, [(2, 1, cert_2), (11, 1, cert_11), (2833, 1, cert_2833)]⟩
def cert_62347 : Cert := ⟨62347, 3, [(2, 1, cert_2), (3, 1, cert_3), (10391, 1, cert_10391)]⟩
def cert_62383 : Cert := ⟨62383, 5, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (281, 1, cert_281)]⟩
def cert_62401 : Cert := ⟨62401, 17, [(2, 6, cert_2), (3, 1, cert_3), (5, 2, cert_5), (13, 1, cert_13)]⟩
def cert_62423 : Cert := ⟨62423, 5, [(2, 1, cert_2), (23, 2, cert_23), (59, 1, cert_59)]⟩
def cert_62459 : Cert := ⟨62459, 6, [(2, 1, cert_2), (11, 1, cert_11), (17, 1, cert_17), (167, 1, cert_167)]⟩
theorem prime_50123 : Nat.Prime 50123 := prime_of_valid (c := cert_50123) (by decide)
theorem prime_50131 : Nat.Prime 50131 := prime_of_valid (c := cert_50131) (by decide)
theorem prime_50147 : Nat.Prime 50147 := prime_of_valid (c := cert_50147) (by decide)
theorem prime_50177 : Nat.Prime 50177 := prime_of_valid (c := cert_50177) (by decide)
theorem prime_50207 : Nat.Prime 50207 := prime_of_valid (c := cert_50207) (by decide)
theorem prime_50221 : Nat.Prime 50221 := prime_of_valid (c := cert_50221) (by decide)
theorem prime_50227 : Nat.Prime 50227 := prime_of_valid (c := cert_50227) (by decide)
theorem prime_50231 : Nat.Prime 50231 := prime_of_valid (c := cert_50231) (by decide)
theorem prime_50261 : Nat.Prime 50261 := prime_of_valid (c := cert_50261) (by decide)
theorem prime_50263 : Nat.Prime 50263 := prime_of_valid (c := cert_50263) (by decide)
theorem prime_50273 : Nat.Prime 50273 := prime_of_valid (c := cert_50273) (by decide)
theorem prime_50291 : Nat.Prime 50291 := prime_of_valid (c := cert_50291) (by decide)
theorem prime_50311 : Nat.Prime 50311 := prime_of_valid (c := cert_50311) (by decide)
theorem prime_50321 : Nat.Prime 50321 := prime_of_valid (c := cert_50321) (by decide)
theorem prime_50329 : Nat.Prime 50329 := prime_of_valid (c := cert_50329) (by decide)
theorem prime_50333 : Nat.Prime 50333 := prime_of_valid (c := cert_50333) (by decide)
theorem prime_50341 : Nat.Prime 50341 := prime_of_valid (c := cert_50341) (by decide)
theorem prime_50359 : Nat.Prime 50359 := prime_of_valid (c := cert_50359) (by decide)
theorem prime_50363 : Nat.Prime 50363 := prime_of_valid (c := cert_50363) (by decide)
theorem prime_50377 : Nat.Prime 50377 := prime_of_valid (c := cert_50377) (by decide)
theorem prime_50383 : Nat.Prime 50383 := prime_of_valid (c := cert_50383) (by decide)
theorem prime_50387 : Nat.Prime 50387 := prime_of_valid (c := cert_50387) (by decide)
theorem prime_50411 : Nat.Prime 50411 := prime_of_valid (c := cert_50411) (by decide)
theorem prime_50417 : Nat.Prime 50417 := prime_of_valid (c := cert_50417) (by decide)
theorem prime_50423 : Nat.Prime 50423 := prime_of_valid (c := cert_50423) (by decide)
theorem prime_50441 : Nat.Prime 50441 := prime_of_valid (c := cert_50441) (by decide)
theorem prime_50459 : Nat.Prime 50459 := prime_of_valid (c := cert_50459) (by decide)
theorem prime_50461 : Nat.Prime 50461 := prime_of_valid (c := cert_50461) (by decide)
theorem prime_50497 : Nat.Prime 50497 := prime_of_valid (c := cert_50497) (by decide)
theorem prime_50503 : Nat.Prime 50503 := prime_of_valid (c := cert_50503) (by decide)
theorem prime_50513 : Nat.Prime 50513 := prime_of_valid (c := cert_50513) (by decide)
theorem prime_50527 : Nat.Prime 50527 := prime_of_valid (c := cert_50527) (by decide)
theorem prime_50539 : Nat.Prime 50539 := prime_of_valid (c := cert_50539) (by decide)
theorem prime_50543 : Nat.Prime 50543 := prime_of_valid (c := cert_50543) (by decide)
theorem prime_50549 : Nat.Prime 50549 := prime_of_valid (c := cert_50549) (by decide)
theorem prime_50551 : Nat.Prime 50551 := prime_of_valid (c := cert_50551) (by decide)
theorem prime_50581 : Nat.Prime 50581 := prime_of_valid (c := cert_50581) (by decide)
theorem prime_50591 : Nat.Prime 50591 := prime_of_valid (c := cert_50591) (by decide)
theorem prime_50599 : Nat.Prime 50599 := prime_of_valid (c := cert_50599) (by decide)
theorem prime_50627 : Nat.Prime 50627 := prime_of_valid (c := cert_50627) (by decide)
theorem prime_50647 : Nat.Prime 50647 := prime_of_valid (c := cert_50647) (by decide)
theorem prime_50651 : Nat.Prime 50651 := prime_of_valid (c := cert_50651) (by decide)
theorem prime_50671 : Nat.Prime 50671 := prime_of_valid (c := cert_50671) (by decide)
theorem prime_50683 : Nat.Prime 50683 := prime_of_valid (c := cert_50683) (by decide)
theorem prime_50707 : Nat.Prime 50707 := prime_of_valid (c := cert_50707) (by decide)
theorem prime_50723 : Nat.Prime 50723 := prime_of_valid (c := cert_50723) (by decide)
theorem prime_50741 : Nat.Prime 50741 := prime_of_valid (c := cert_50741) (by decide)
theorem prime_50773 : Nat.Prime 50773 := prime_of_valid (c := cert_50773) (by decide)
theorem prime_50777 : Nat.Prime 50777 := prime_of_valid (c := cert_50777) (by decide)
theorem prime_50789 : Nat.Prime 50789 := prime_of_valid (c := cert_50789) (by decide)
theorem prime_50821 : Nat.Prime 50821 := prime_of_valid (c := cert_50821) (by decide)
theorem prime_50833 : Nat.Prime 50833 := prime_of_valid (c := cert_50833) (by decide)
theorem prime_50839 : Nat.Prime 50839 := prime_of_valid (c := cert_50839) (by decide)
theorem prime_50849 : Nat.Prime 50849 := prime_of_valid (c := cert_50849) (by decide)
theorem prime_50857 : Nat.Prime 50857 := prime_of_valid (c := cert_50857) (by decide)
theorem prime_50873 : Nat.Prime 50873 := prime_of_valid (c := cert_50873) (by decide)
theorem prime_50891 : Nat.Prime 50891 := prime_of_valid (c := cert_50891) (by decide)
theorem prime_50893 : Nat.Prime 50893 := prime_of_valid (c := cert_50893) (by decide)
theorem prime_50909 : Nat.Prime 50909 := prime_of_valid (c := cert_50909) (by decide)
theorem prime_50923 : Nat.Prime 50923 := prime_of_valid (c := cert_50923) (by decide)
theorem prime_50929 : Nat.Prime 50929 := prime_of_valid (c := cert_50929) (by decide)
theorem prime_50951 : Nat.Prime 50951 := prime_of_valid (c := cert_50951) (by decide)
theorem prime_50957 : Nat.Prime 50957 := prime_of_valid (c := cert_50957) (by decide)
theorem prime_50969 : Nat.Prime 50969 := prime_of_valid (c := cert_50969) (by decide)
theorem prime_50971 : Nat.Prime 50971 := prime_of_valid (c := cert_50971) (by decide)
theorem prime_50989 : Nat.Prime 50989 := prime_of_valid (c := cert_50989) (by decide)
theorem prime_50993 : Nat.Prime 50993 := prime_of_valid (c := cert_50993) (by decide)
theorem prime_51001 : Nat.Prime 51001 := prime_of_valid (c := cert_51001) (by decide)
theorem prime_51031 : Nat.Prime 51031 := prime_of_valid (c := cert_51031) (by decide)
theorem prime_51043 : Nat.Prime 51043 := prime_of_valid (c := cert_51043) (by decide)
theorem prime_51047 : Nat.Prime 51047 := prime_of_valid (c := cert_51047) (by decide)
theorem prime_51059 : Nat.Prime 51059 := prime_of_valid (c := cert_51059) (by decide)
theorem prime_51061 : Nat.Prime 51061 := prime_of_valid (c := cert_51061) (by decide)
theorem prime_51071 : Nat.Prime 51071 := prime_of_valid (c := cert_51071) (by decide)
theorem prime_51133 : Nat.Prime 51133 := prime_of_valid (c := cert_51133) (by decide)
theorem prime_51137 : Nat.Prime 51137 := prime_of_valid (c := cert_51137) (by decide)
theorem prime_51151 : Nat.Prime 51151 := prime_of_valid (c := cert_51151) (by decide)
theorem prime_51157 : Nat.Prime 51157 := prime_of_valid (c := cert_51157) (by decide)
theorem prime_51169 : Nat.Prime 51169 := prime_of_valid (c := cert_51169) (by decide)
theorem prime_51193 : Nat.Prime 51193 := prime_of_valid (c := cert_51193) (by decide)
theorem prime_51197 : Nat.Prime 51197 := prime_of_valid (c := cert_51197) (by decide)
theorem prime_51199 : Nat.Prime 51199 := prime_of_valid (c := cert_51199) (by decide)
theorem prime_51203 : Nat.Prime 51203 := prime_of_valid (c := cert_51203) (by decide)
theorem prime_51217 : Nat.Prime 51217 := prime_of_valid (c := cert_51217) (by decide)
theorem prime_51229 : Nat.Prime 51229 := prime_of_valid (c := cert_51229) (by decide)
theorem prime_51239 : Nat.Prime 51239 := prime_of_valid (c := cert_51239) (by decide)
theorem prime_51241 : Nat.Prime 51241 := prime_of_valid (c := cert_51241) (by decide)
theorem prime_51257 : Nat.Prime 51257 := prime_of_valid (c := cert_51257) (by decide)
theorem prime_51263 : Nat.Prime 51263 := prime_of_valid (c := cert_51263) (by decide)
theorem prime_51283 : Nat.Prime 51283 := prime_of_valid (c := cert_51283) (by decide)
theorem prime_51287 : Nat.Prime 51287 := prime_of_valid (c := cert_51287) (by decide)
theorem prime_51329 : Nat.Prime 51329 := prime_of_valid (c := cert_51329) (by decide)
theorem prime_51341 : Nat.Prime 51341 := prime_of_valid (c := cert_51341) (by decide)
theorem prime_51343 : Nat.Prime 51343 := prime_of_valid (c := cert_51343) (by decide)
theorem prime_51347 : Nat.Prime 51347 := prime_of_valid (c := cert_51347) (by decide)
theorem prime_51349 : Nat.Prime 51349 := prime_of_valid (c := cert_51349) (by decide)
theorem prime_51361 : Nat.Prime 51361 := prime_of_valid (c := cert_51361) (by decide)
theorem prime_51383 : Nat.Prime 51383 := prime_of_valid (c := cert_51383) (by decide)
theorem prime_51407 : Nat.Prime 51407 := prime_of_valid (c := cert_51407) (by decide)
theorem prime_51413 : Nat.Prime 51413 := prime_of_valid (c := cert_51413) (by decide)
theorem prime_51421 : Nat.Prime 51421 := prime_of_valid (c := cert_51421) (by decide)
theorem prime_51427 : Nat.Prime 51427 := prime_of_valid (c := cert_51427) (by decide)
theorem prime_51431 : Nat.Prime 51431 := prime_of_valid (c := cert_51431) (by decide)
theorem prime_51439 : Nat.Prime 51439 := prime_of_valid (c := cert_51439) (by decide)
theorem prime_51449 : Nat.Prime 51449 := prime_of_valid (c := cert_51449) (by decide)
theorem prime_51461 : Nat.Prime 51461 := prime_of_valid (c := cert_51461) (by decide)
theorem prime_51473 : Nat.Prime 51473 := prime_of_valid (c := cert_51473) (by decide)
theorem prime_51479 : Nat.Prime 51479 := prime_of_valid (c := cert_51479) (by decide)
theorem prime_51481 : Nat.Prime 51481 := prime_of_valid (c := cert_51481) (by decide)
theorem prime_51487 : Nat.Prime 51487 := prime_of_valid (c := cert_51487) (by decide)
theorem prime_51503 : Nat.Prime 51503 := prime_of_valid (c := cert_51503) (by decide)
theorem prime_51511 : Nat.Prime 51511 := prime_of_valid (c := cert_51511) (by decide)
theorem prime_51517 : Nat.Prime 51517 := prime_of_valid (c := cert_51517) (by decide)
theorem prime_51521 : Nat.Prime 51521 := prime_of_valid (c := cert_51521) (by decide)
theorem prime_51539 : Nat.Prime 51539 := prime_of_valid (c := cert_51539) (by decide)
theorem prime_51563 : Nat.Prime 51563 := prime_of_valid (c := cert_51563) (by decide)
theorem prime_51577 : Nat.Prime 51577 := prime_of_valid (c := cert_51577) (by decide)
theorem prime_51581 : Nat.Prime 51581 := prime_of_valid (c := cert_51581) (by decide)
theorem prime_51593 : Nat.Prime 51593 := prime_of_valid (c := cert_51593) (by decide)
theorem prime_51599 : Nat.Prime 51599 := prime_of_valid (c := cert_51599) (by decide)
theorem prime_51607 : Nat.Prime 51607 := prime_of_valid (c := cert_51607) (by decide)
theorem prime_51613 : Nat.Prime 51613 := prime_of_valid (c := cert_51613) (by decide)
theorem prime_51631 : Nat.Prime 51631 := prime_of_valid (c := cert_51631) (by decide)
theorem prime_51637 : Nat.Prime 51637 := prime_of_valid (c := cert_51637) (by decide)
theorem prime_51647 : Nat.Prime 51647 := prime_of_valid (c := cert_51647) (by decide)
theorem prime_51659 : Nat.Prime 51659 := prime_of_valid (c := cert_51659) (by decide)
theorem prime_51679 : Nat.Prime 51679 := prime_of_valid (c := cert_51679) (by decide)
theorem prime_51683 : Nat.Prime 51683 := prime_of_valid (c := cert_51683) (by decide)
theorem prime_51691 : Nat.Prime 51691 := prime_of_valid (c := cert_51691) (by decide)
theorem prime_51713 : Nat.Prime 51713 := prime_of_valid (c := cert_51713) (by decide)
theorem prime_51721 : Nat.Prime 51721 := prime_of_valid (c := cert_51721) (by decide)
theorem prime_51749 : Nat.Prime 51749 := prime_of_valid (c := cert_51749) (by decide)
theorem prime_51767 : Nat.Prime 51767 := prime_of_valid (c := cert_51767) (by decide)
theorem prime_51769 : Nat.Prime 51769 := prime_of_valid (c := cert_51769) (by decide)
theorem prime_51787 : Nat.Prime 51787 := prime_of_valid (c := cert_51787) (by decide)
theorem prime_51797 : Nat.Prime 51797 := prime_of_valid (c := cert_51797) (by decide)
theorem prime_51803 : Nat.Prime 51803 := prime_of_valid (c := cert_51803) (by decide)
theorem prime_51817 : Nat.Prime 51817 := prime_of_valid (c := cert_51817) (by decide)
theorem prime_51827 : Nat.Prime 51827 := prime_of_valid (c := cert_51827) (by decide)
theorem prime_51829 : Nat.Prime 51829 := prime_of_valid (c := cert_51829) (by decide)
theorem prime_51839 : Nat.Prime 51839 := prime_of_valid (c := cert_51839) (by decide)
theorem prime_51859 : Nat.Prime 51859 := prime_of_valid (c := cert_51859) (by decide)
theorem prime_51893 : Nat.Prime 51893 := prime_of_valid (c := cert_51893) (by decide)
theorem prime_51899 : Nat.Prime 51899 := prime_of_valid (c := cert_51899) (by decide)
theorem prime_51907 : Nat.Prime 51907 := prime_of_valid (c := cert_51907) (by decide)
theorem prime_51913 : Nat.Prime 51913 := prime_of_valid (c := cert_51913) (by decide)
theorem prime_51929 : Nat.Prime 51929 := prime_of_valid (c := cert_51929) (by decide)
theorem prime_51941 : Nat.Prime 51941 := prime_of_valid (c := cert_51941) (by decide)
theorem prime_51949 : Nat.Prime 51949 := prime_of_valid (c := cert_51949) (by decide)
theorem prime_51971 : Nat.Prime 51971 := prime_of_valid (c := cert_51971) (by decide)
theorem prime_51973 : Nat.Prime 51973 := prime_of_valid (c := cert_51973) (by decide)
theorem prime_51977 : Nat.Prime 51977 := prime_of_valid (c := cert_51977) (by decide)
theorem prime_51991 : Nat.Prime 51991 := prime_of_valid (c := cert_51991) (by decide)
theorem prime_52051 : Nat.Prime 52051 := prime_of_valid (c := cert_52051) (by decide)
theorem prime_52057 : Nat.Prime 52057 := prime_of_valid (c := cert_52057) (by decide)
theorem prime_52067 : Nat.Prime 52067 := prime_of_valid (c := cert_52067) (by decide)
theorem prime_52069 : Nat.Prime 52069 := prime_of_valid (c := cert_52069) (by decide)
theorem prime_52081 : Nat.Prime 52081 := prime_of_valid (c := cert_52081) (by decide)
theorem prime_52103 : Nat.Prime 52103 := prime_of_valid (c := cert_52103) (by decide)
theorem prime_52121 : Nat.Prime 52121 := prime_of_valid (c := cert_52121) (by decide)
theorem prime_52127 : Nat.Prime 52127 := prime_of_valid (c := cert_52127) (by decide)
theorem prime_52147 : Nat.Prime 52147 := prime_of_valid (c := cert_52147) (by decide)
theorem prime_52153 : Nat.Prime 52153 := prime_of_valid (c := cert_52153) (by decide)
theorem prime_52163 : Nat.Prime 52163 := prime_of_valid (c := cert_52163) (by decide)
theorem prime_52183 : Nat.Prime 52183 := prime_of_valid (c := cert_52183) (by decide)
theorem prime_52189 : Nat.Prime 52189 := prime_of_valid (c := cert_52189) (by decide)
theorem prime_52201 : Nat.Prime 52201 := prime_of_valid (c := cert_52201) (by decide)
theorem prime_52237 : Nat.Prime 52237 := prime_of_valid (c := cert_52237) (by decide)
theorem prime_52249 : Nat.Prime 52249 := prime_of_valid (c := cert_52249) (by decide)
theorem prime_52259 : Nat.Prime 52259 := prime_of_valid (c := cert_52259) (by decide)
theorem prime_52267 : Nat.Prime 52267 := prime_of_valid (c := cert_52267) (by decide)
theorem prime_52289 : Nat.Prime 52289 := prime_of_valid (c := cert_52289) (by decide)
theorem prime_52291 : Nat.Prime 52291 := prime_of_valid (c := cert_52291) (by decide)
theorem prime_52313 : Nat.Prime 52313 := prime_of_valid (c := cert_52313) (by decide)
theorem prime_52321 : Nat.Prime 52321 := prime_of_valid (c := cert_52321) (by decide)
theorem prime_52361 : Nat.Prime 52361 := prime_of_valid (c := cert_52361) (by decide)
theorem prime_52363 : Nat.Prime 52363 := prime_of_valid (c := cert_52363) (by decide)
theorem prime_52369 : Nat.Prime 52369 := prime_of_valid (c := cert_52369) (by decide)
theorem prime_52379 : Nat.Prime 52379 := prime_of_valid (c := cert_52379) (by decide)
theorem prime_52387 : Nat.Prime 52387 := prime_of_valid (c := cert_52387) (by decide)
theorem prime_52391 : Nat.Prime 52391 := prime_of_valid (c := cert_52391) (by decide)
theorem prime_52433 : Nat.Prime 52433 := prime_of_valid (c := cert_52433) (by decide)
theorem prime_52453 : Nat.Prime 52453 := prime_of_valid (c := cert_52453) (by decide)
theorem prime_52457 : Nat.Prime 52457 := prime_of_valid (c := cert_52457) (by decide)
theorem prime_52489 : Nat.Prime 52489 := prime_of_valid (c := cert_52489) (by decide)
theorem prime_52501 : Nat.Prime 52501 := prime_of_valid (c := cert_52501) (by decide)
theorem prime_52511 : Nat.Prime 52511 := prime_of_valid (c := cert_52511) (by decide)
theorem prime_52517 : Nat.Prime 52517 := prime_of_valid (c := cert_52517) (by decide)
theorem prime_52529 : Nat.Prime 52529 := prime_of_valid (c := cert_52529) (by decide)
theorem prime_52541 : Nat.Prime 52541 := prime_of_valid (c := cert_52541) (by decide)
theorem prime_52553 : Nat.Prime 52553 := prime_of_valid (c := cert_52553) (by decide)
theorem prime_52561 : Nat.Prime 52561 := prime_of_valid (c := cert_52561) (by decide)
theorem prime_52567 : Nat.Prime 52567 := prime_of_valid (c := cert_52567) (by decide)
theorem prime_52571 : Nat.Prime 52571 := prime_of_valid (c := cert_52571) (by decide)
theorem prime_52579 : Nat.Prime 52579 := prime_of_valid (c := cert_52579) (by decide)
theorem prime_52583 : Nat.Prime 52583 := prime_of_valid (c := cert_52583) (by decide)
theorem prime_52609 : Nat.Prime 52609 := prime_of_valid (c := cert_52609) (by decide)
theorem prime_52627 : Nat.Prime 52627 := prime_of_valid (c := cert_52627) (by decide)
theorem prime_52631 : Nat.Prime 52631 := prime_of_valid (c := cert_52631) (by decide)
theorem prime_52639 : Nat.Prime 52639 := prime_of_valid (c := cert_52639) (by decide)
theorem prime_52667 : Nat.Prime 52667 := prime_of_valid (c := cert_52667) (by decide)
theorem prime_52673 : Nat.Prime 52673 := prime_of_valid (c := cert_52673) (by decide)
theorem prime_52691 : Nat.Prime 52691 := prime_of_valid (c := cert_52691) (by decide)
theorem prime_52697 : Nat.Prime 52697 := prime_of_valid (c := cert_52697) (by decide)
theorem prime_52709 : Nat.Prime 52709 := prime_of_valid (c := cert_52709) (by decide)
theorem prime_52711 : Nat.Prime 52711 := prime_of_valid (c := cert_52711) (by decide)
theorem prime_52721 : Nat.Prime 52721 := prime_of_valid (c := cert_52721) (by decide)
theorem prime_52727 : Nat.Prime 52727 := prime_of_valid (c := cert_52727) (by decide)
theorem prime_52733 : Nat.Prime 52733 := prime_of_valid (c := cert_52733) (by decide)
theorem prime_52747 : Nat.Prime 52747 := prime_of_valid (c := cert_52747) (by decide)
theorem prime_52757 : Nat.Prime 52757 := prime_of_valid (c := cert_52757) (by decide)
theorem prime_52783 : Nat.Prime 52783 := prime_of_valid (c := cert_52783) (by decide)
theorem prime_52807 : Nat.Prime 52807 := prime_of_valid (c := cert_52807) (by decide)
theorem prime_52813 : Nat.Prime 52813 := prime_of_valid (c := cert_52813) (by decide)
theorem prime_52817 : Nat.Prime 52817 := prime_of_valid (c := cert_52817) (by decide)
theorem prime_52837 : Nat.Prime 52837 := prime_of_valid (c := cert_52837) (by decide)
theorem prime_52861 : Nat.Prime 52861 := prime_of_valid (c := cert_52861) (by decide)
theorem prime_52879 : Nat.Prime 52879 := prime_of_valid (c := cert_52879) (by decide)
theorem prime_52883 : Nat.Prime 52883 := prime_of_valid (c := cert_52883) (by decide)
theorem prime_52889 : Nat.Prime 52889 := prime_of_valid (c := cert_52889) (by decide)
theorem prime_52901 : Nat.Prime 52901 := prime_of_valid (c := cert_52901) (by decide)
theorem prime_52903 : Nat.Prime 52903 := prime_of_valid (c := cert_52903) (by decide)
theorem prime_52919 : Nat.Prime 52919 := prime_of_valid (c := cert_52919) (by decide)
theorem prime_52937 : Nat.Prime 52937 := prime_of_valid (c := cert_52937) (by decide)
theorem prime_52951 : Nat.Prime 52951 := prime_of_valid (c := cert_52951) (by decide)
theorem prime_52957 : Nat.Prime 52957 := prime_of_valid (c := cert_52957) (by decide)
theorem prime_52963 : Nat.Prime 52963 := prime_of_valid (c := cert_52963) (by decide)
theorem prime_52973 : Nat.Prime 52973 := prime_of_valid (c := cert_52973) (by decide)
theorem prime_52981 : Nat.Prime 52981 := prime_of_valid (c := cert_52981) (by decide)
theorem prime_52999 : Nat.Prime 52999 := prime_of_valid (c := cert_52999) (by decide)
theorem prime_53003 : Nat.Prime 53003 := prime_of_valid (c := cert_53003) (by decide)
theorem prime_53017 : Nat.Prime 53017 := prime_of_valid (c := cert_53017) (by decide)
theorem prime_53047 : Nat.Prime 53047 := prime_of_valid (c := cert_53047) (by decide)
theorem prime_53051 : Nat.Prime 53051 := prime_of_valid (c := cert_53051) (by decide)
theorem prime_53069 : Nat.Prime 53069 := prime_of_valid (c := cert_53069) (by decide)
theorem prime_53077 : Nat.Prime 53077 := prime_of_valid (c := cert_53077) (by decide)
theorem prime_53087 : Nat.Prime 53087 := prime_of_valid (c := cert_53087) (by decide)
theorem prime_53093 : Nat.Prime 53093 := prime_of_valid (c := cert_53093) (by decide)
theorem prime_53101 : Nat.Prime 53101 := prime_of_valid (c := cert_53101) (by decide)
theorem prime_53113 : Nat.Prime 53113 := prime_of_valid (c := cert_53113) (by decide)
theorem prime_53147 : Nat.Prime 53147 := prime_of_valid (c := cert_53147) (by decide)
theorem prime_53161 : Nat.Prime 53161 := prime_of_valid (c := cert_53161) (by decide)
theorem prime_53171 : Nat.Prime 53171 := prime_of_valid (c := cert_53171) (by decide)
theorem prime_53173 : Nat.Prime 53173 := prime_of_valid (c := cert_53173) (by decide)
theorem prime_53189 : Nat.Prime 53189 := prime_of_valid (c := cert_53189) (by decide)
theorem prime_53197 : Nat.Prime 53197 := prime_of_valid (c := cert_53197) (by decide)
theorem prime_53201 : Nat.Prime 53201 := prime_of_valid (c := cert_53201) (by decide)
theorem prime_53231 : Nat.Prime 53231 := prime_of_valid (c := cert_53231) (by decide)
theorem prime_53233 : Nat.Prime 53233 := prime_of_valid (c := cert_53233) (by decide)
theorem prime_53239 : Nat.Prime 53239 := prime_of_valid (c := cert_53239) (by decide)
theorem prime_53267 : Nat.Prime 53267 := prime_of_valid (c := cert_53267) (by decide)
theorem prime_53269 : Nat.Prime 53269 := prime_of_valid (c := cert_53269) (by decide)
theorem prime_53279 : Nat.Prime 53279 := prime_of_valid (c := cert_53279) (by decide)
theorem prime_53281 : Nat.Prime 53281 := prime_of_valid (c := cert_53281) (by decide)
theorem prime_53299 : Nat.Prime 53299 := prime_of_valid (c := cert_53299) (by decide)
theorem prime_53309 : Nat.Prime 53309 := prime_of_valid (c := cert_53309) (by decide)
theorem prime_53323 : Nat.Prime 53323 := prime_of_valid (c := cert_53323) (by decide)
theorem prime_53327 : Nat.Prime 53327 := prime_of_valid (c := cert_53327) (by decide)
theorem prime_53353 : Nat.Prime 53353 := prime_of_valid (c := cert_53353) (by decide)
theorem prime_53359 : Nat.Prime 53359 := prime_of_valid (c := cert_53359) (by decide)
theorem prime_53377 : Nat.Prime 53377 := prime_of_valid (c := cert_53377) (by decide)
theorem prime_53381 : Nat.Prime 53381 := prime_of_valid (c := cert_53381) (by decide)
theorem prime_53401 : Nat.Prime 53401 := prime_of_valid (c := cert_53401) (by decide)
theorem prime_53411 : Nat.Prime 53411 := prime_of_valid (c := cert_53411) (by decide)
theorem prime_53419 : Nat.Prime 53419 := prime_of_valid (c := cert_53419) (by decide)
theorem prime_53437 : Nat.Prime 53437 := prime_of_valid (c := cert_53437) (by decide)
theorem prime_53441 : Nat.Prime 53441 := prime_of_valid (c := cert_53441) (by decide)
theorem prime_53453 : Nat.Prime 53453 := prime_of_valid (c := cert_53453) (by decide)
theorem prime_53479 : Nat.Prime 53479 := prime_of_valid (c := cert_53479) (by decide)
theorem prime_53503 : Nat.Prime 53503 := prime_of_valid (c := cert_53503) (by decide)
theorem prime_53507 : Nat.Prime 53507 := prime_of_valid (c := cert_53507) (by decide)
theorem prime_53527 : Nat.Prime 53527 := prime_of_valid (c := cert_53527) (by decide)
theorem prime_53549 : Nat.Prime 53549 := prime_of_valid (c := cert_53549) (by decide)
theorem prime_53551 : Nat.Prime 53551 := prime_of_valid (c := cert_53551) (by decide)
theorem prime_53591 : Nat.Prime 53591 := prime_of_valid (c := cert_53591) (by decide)
theorem prime_53593 : Nat.Prime 53593 := prime_of_valid (c := cert_53593) (by decide)
theorem prime_53597 : Nat.Prime 53597 := prime_of_valid (c := cert_53597) (by decide)
theorem prime_53609 : Nat.Prime 53609 := prime_of_valid (c := cert_53609) (by decide)
theorem prime_53611 : Nat.Prime 53611 := prime_of_valid (c := cert_53611) (by decide)
theorem prime_53617 : Nat.Prime 53617 := prime_of_valid (c := cert_53617) (by decide)
theorem prime_53623 : Nat.Prime 53623 := prime_of_valid (c := cert_53623) (by decide)
theorem prime_53629 : Nat.Prime 53629 := prime_of_valid (c := cert_53629) (by decide)
theorem prime_53633 : Nat.Prime 53633 := prime_of_valid (c := cert_53633) (by decide)
theorem prime_53639 : Nat.Prime 53639 := prime_of_valid (c := cert_53639) (by decide)
theorem prime_53653 : Nat.Prime 53653 := prime_of_valid (c := cert_53653) (by decide)
theorem prime_53681 : Nat.Prime 53681 := prime_of_valid (c := cert_53681) (by decide)
theorem prime_53699 : Nat.Prime 53699 := prime_of_valid (c := cert_53699) (by decide)
theorem prime_53717 : Nat.Prime 53717 := prime_of_valid (c := cert_53717) (by decide)
theorem prime_53719 : Nat.Prime 53719 := prime_of_valid (c := cert_53719) (by decide)
theorem prime_53731 : Nat.Prime 53731 := prime_of_valid (c := cert_53731) (by decide)
theorem prime_53759 : Nat.Prime 53759 := prime_of_valid (c := cert_53759) (by decide)
theorem prime_53773 : Nat.Prime 53773 := prime_of_valid (c := cert_53773) (by decide)
theorem prime_53777 : Nat.Prime 53777 := prime_of_valid (c := cert_53777) (by decide)
theorem prime_53783 : Nat.Prime 53783 := prime_of_valid (c := cert_53783) (by decide)
theorem prime_53791 : Nat.Prime 53791 := prime_of_valid (c := cert_53791) (by decide)
theorem prime_53813 : Nat.Prime 53813 := prime_of_valid (c := cert_53813) (by decide)
theorem prime_53819 : Nat.Prime 53819 := prime_of_valid (c := cert_53819) (by decide)
theorem prime_53831 : Nat.Prime 53831 := prime_of_valid (c := cert_53831) (by decide)
theorem prime_53849 : Nat.Prime 53849 := prime_of_valid (c := cert_53849) (by decide)
theorem prime_53881 : Nat.Prime 53881 := prime_of_valid (c := cert_53881) (by decide)
theorem prime_53887 : Nat.Prime 53887 := prime_of_valid (c := cert_53887) (by decide)
theorem prime_53897 : Nat.Prime 53897 := prime_of_valid (c := cert_53897) (by decide)
theorem prime_53899 : Nat.Prime 53899 := prime_of_valid (c := cert_53899) (by decide)
theorem prime_53917 : Nat.Prime 53917 := prime_of_valid (c := cert_53917) (by decide)
theorem prime_53923 : Nat.Prime 53923 := prime_of_valid (c := cert_53923) (by decide)
theorem prime_53927 : Nat.Prime 53927 := prime_of_valid (c := cert_53927) (by decide)
theorem prime_53939 : Nat.Prime 53939 := prime_of_valid (c := cert_53939) (by decide)
theorem prime_53951 : Nat.Prime 53951 := prime_of_valid (c := cert_53951) (by decide)
theorem prime_53959 : Nat.Prime 53959 := prime_of_valid (c := cert_53959) (by decide)
theorem prime_53987 : Nat.Prime 53987 := prime_of_valid (c := cert_53987) (by decide)
theorem prime_53993 : Nat.Prime 53993 := prime_of_valid (c := cert_53993) (by decide)
theorem prime_54011 : Nat.Prime 54011 := prime_of_valid (c := cert_54011) (by decide)
theorem prime_54013 : Nat.Prime 54013 := prime_of_valid (c := cert_54013) (by decide)
theorem prime_54037 : Nat.Prime 54037 := prime_of_valid (c := cert_54037) (by decide)
theorem prime_54049 : Nat.Prime 54049 := prime_of_valid (c := cert_54049) (by decide)
theorem prime_54059 : Nat.Prime 54059 := prime_of_valid (c := cert_54059) (by decide)
theorem prime_54083 : Nat.Prime 54083 := prime_of_valid (c := cert_54083) (by decide)
theorem prime_54091 : Nat.Prime 54091 := prime_of_valid (c := cert_54091) (by decide)
theorem prime_54101 : Nat.Prime 54101 := prime_of_valid (c := cert_54101) (by decide)
theorem prime_54121 : Nat.Prime 54121 := prime_of_valid (c := cert_54121) (by decide)
theorem prime_54133 : Nat.Prime 54133 := prime_of_valid (c := cert_54133) (by decide)
theorem prime_54139 : Nat.Prime 54139 := prime_of_valid (c := cert_54139) (by decide)
theorem prime_54151 : Nat.Prime 54151 := prime_of_valid (c := cert_54151) (by decide)
theorem prime_54163 : Nat.Prime 54163 := prime_of_valid (c := cert_54163) (by decide)
theorem prime_54167 : Nat.Prime 54167 := prime_of_valid (c := cert_54167) (by decide)
theorem prime_54181 : Nat.Prime 54181 := prime_of_valid (c := cert_54181) (by decide)
theorem prime_54193 : Nat.Prime 54193 := prime_of_valid (c := cert_54193) (by decide)
theorem prime_54217 : Nat.Prime 54217 := prime_of_valid (c := cert_54217) (by decide)
theorem prime_54251 : Nat.Prime 54251 := prime_of_valid (c := cert_54251) (by decide)
theorem prime_54277 : Nat.Prime 54277 := prime_of_valid (c := cert_54277) (by decide)
theorem prime_54287 : Nat.Prime 54287 := prime_of_valid (c := cert_54287) (by decide)
theorem prime_54293 : Nat.Prime 54293 := prime_of_valid (c := cert_54293) (by decide)
theorem prime_54311 : Nat.Prime 54311 := prime_of_valid (c := cert_54311) (by decide)
theorem prime_54319 : Nat.Prime 54319 := prime_of_valid (c := cert_54319) (by decide)
theorem prime_54323 : Nat.Prime 54323 := prime_of_valid (c := cert_54323) (by decide)
theorem prime_54331 : Nat.Prime 54331 := prime_of_valid (c := cert_54331) (by decide)
theorem prime_54347 : Nat.Prime 54347 := prime_of_valid (c := cert_54347) (by decide)
theorem prime_54361 : Nat.Prime 54361 := prime_of_valid (c := cert_54361) (by decide)
theorem prime_54367 : Nat.Prime 54367 := prime_of_valid (c := cert_54367) (by decide)
theorem prime_54371 : Nat.Prime 54371 := prime_of_valid (c := cert_54371) (by decide)
theorem prime_54401 : Nat.Prime 54401 := prime_of_valid (c := cert_54401) (by decide)
theorem prime_54403 : Nat.Prime 54403 := prime_of_valid (c := cert_54403) (by decide)
theorem prime_54409 : Nat.Prime 54409 := prime_of_valid (c := cert_54409) (by decide)
theorem prime_54413 : Nat.Prime 54413 := prime_of_valid (c := cert_54413) (by decide)
theorem prime_54421 : Nat.Prime 54421 := prime_of_valid (c := cert_54421) (by decide)
theorem prime_54437 : Nat.Prime 54437 := prime_of_valid (c := cert_54437) (by decide)
theorem prime_54443 : Nat.Prime 54443 := prime_of_valid (c := cert_54443) (by decide)
theorem prime_54449 : Nat.Prime 54449 := prime_of_valid (c := cert_54449) (by decide)
theorem prime_54469 : Nat.Prime 54469 := prime_of_valid (c := cert_54469) (by decide)
theorem prime_54493 : Nat.Prime 54493 := prime_of_valid (c := cert_54493) (by decide)
theorem prime_54497 : Nat.Prime 54497 := prime_of_valid (c := cert_54497) (by decide)
theorem prime_54499 : Nat.Prime 54499 := prime_of_valid (c := cert_54499) (by decide)
theorem prime_54517 : Nat.Prime 54517 := prime_of_valid (c := cert_54517) (by decide)
theorem prime_54521 : Nat.Prime 54521 := prime_of_valid (c := cert_54521) (by decide)
theorem prime_54539 : Nat.Prime 54539 := prime_of_valid (c := cert_54539) (by decide)
theorem prime_54541 : Nat.Prime 54541 := prime_of_valid (c := cert_54541) (by decide)
theorem prime_54547 : Nat.Prime 54547 := prime_of_valid (c := cert_54547) (by decide)
theorem prime_54559 : Nat.Prime 54559 := prime_of_valid (c := cert_54559) (by decide)
theorem prime_54563 : Nat.Prime 54563 := prime_of_valid (c := cert_54563) (by decide)
theorem prime_54577 : Nat.Prime 54577 := prime_of_valid (c := cert_54577) (by decide)
theorem prime_54581 : Nat.Prime 54581 := prime_of_valid (c := cert_54581) (by decide)
theorem prime_54601 : Nat.Prime 54601 := prime_of_valid (c := cert_54601) (by decide)
theorem prime_54617 : Nat.Prime 54617 := prime_of_valid (c := cert_54617) (by decide)
theorem prime_54623 : Nat.Prime 54623 := prime_of_valid (c := cert_54623) (by decide)
theorem prime_54629 : Nat.Prime 54629 := prime_of_valid (c := cert_54629) (by decide)
theorem prime_54631 : Nat.Prime 54631 := prime_of_valid (c := cert_54631) (by decide)
theorem prime_54647 : Nat.Prime 54647 := prime_of_valid (c := cert_54647) (by decide)
theorem prime_54667 : Nat.Prime 54667 := prime_of_valid (c := cert_54667) (by decide)
theorem prime_54673 : Nat.Prime 54673 := prime_of_valid (c := cert_54673) (by decide)
theorem prime_54679 : Nat.Prime 54679 := prime_of_valid (c := cert_54679) (by decide)
theorem prime_54709 : Nat.Prime 54709 := prime_of_valid (c := cert_54709) (by decide)
theorem prime_54713 : Nat.Prime 54713 := prime_of_valid (c := cert_54713) (by decide)
theorem prime_54721 : Nat.Prime 54721 := prime_of_valid (c := cert_54721) (by decide)
theorem prime_54727 : Nat.Prime 54727 := prime_of_valid (c := cert_54727) (by decide)
theorem prime_54751 : Nat.Prime 54751 := prime_of_valid (c := cert_54751) (by decide)
theorem prime_54767 : Nat.Prime 54767 := prime_of_valid (c := cert_54767) (by decide)
theorem prime_54773 : Nat.Prime 54773 := prime_of_valid (c := cert_54773) (by decide)
theorem prime_54779 : Nat.Prime 54779 := prime_of_valid (c := cert_54779) (by decide)
theorem prime_54787 : Nat.Prime 54787 := prime_of_valid (c := cert_54787) (by decide)
theorem prime_54799 : Nat.Prime 54799 := prime_of_valid (c := cert_54799) (by decide)
theorem prime_54829 : Nat.Prime 54829 := prime_of_valid (c := cert_54829) (by decide)
theorem prime_54833 : Nat.Prime 54833 := prime_of_valid (c := cert_54833) (by decide)
theorem prime_54851 : Nat.Prime 54851 := prime_of_valid (c := cert_54851) (by decide)
theorem prime_54869 : Nat.Prime 54869 := prime_of_valid (c := cert_54869) (by decide)
theorem prime_54877 : Nat.Prime 54877 := prime_of_valid (c := cert_54877) (by decide)
theorem prime_54881 : Nat.Prime 54881 := prime_of_valid (c := cert_54881) (by decide)
theorem prime_54907 : Nat.Prime 54907 := prime_of_valid (c := cert_54907) (by decide)
theorem prime_54917 : Nat.Prime 54917 := prime_of_valid (c := cert_54917) (by decide)
theorem prime_54941 : Nat.Prime 54941 := prime_of_valid (c := cert_54941) (by decide)
theorem prime_54949 : Nat.Prime 54949 := prime_of_valid (c := cert_54949) (by decide)
theorem prime_54959 : Nat.Prime 54959 := prime_of_valid (c := cert_54959) (by decide)
theorem prime_54979 : Nat.Prime 54979 := prime_of_valid (c := cert_54979) (by decide)
theorem prime_54983 : Nat.Prime 54983 := prime_of_valid (c := cert_54983) (by decide)
theorem prime_55001 : Nat.Prime 55001 := prime_of_valid (c := cert_55001) (by decide)
theorem prime_55009 : Nat.Prime 55009 := prime_of_valid (c := cert_55009) (by decide)
theorem prime_55021 : Nat.Prime 55021 := prime_of_valid (c := cert_55021) (by decide)
theorem prime_55049 : Nat.Prime 55049 := prime_of_valid (c := cert_55049) (by decide)
theorem prime_55057 : Nat.Prime 55057 := prime_of_valid (c := cert_55057) (by decide)
theorem prime_55061 : Nat.Prime 55061 := prime_of_valid (c := cert_55061) (by decide)
theorem prime_55073 : Nat.Prime 55073 := prime_of_valid (c := cert_55073) (by decide)
theorem prime_55079 : Nat.Prime 55079 := prime_of_valid (c := cert_55079) (by decide)
theorem prime_55103 : Nat.Prime 55103 := prime_of_valid (c := cert_55103) (by decide)
theorem prime_55109 : Nat.Prime 55109 := prime_of_valid (c := cert_55109) (by decide)
theorem prime_55117 : Nat.Prime 55117 := prime_of_valid (c := cert_55117) (by decide)
theorem prime_55127 : Nat.Prime 55127 := prime_of_valid (c := cert_55127) (by decide)
theorem prime_55147 : Nat.Prime 55147 := prime_of_valid (c := cert_55147) (by decide)
theorem prime_55163 : Nat.Prime 55163 := prime_of_valid (c := cert_55163) (by decide)
theorem prime_55171 : Nat.Prime 55171 := prime_of_valid (c := cert_55171) (by decide)
theorem prime_55201 : Nat.Prime 55201 := prime_of_valid (c := cert_55201) (by decide)
theorem prime_55207 : Nat.Prime 55207 := prime_of_valid (c := cert_55207) (by decide)
theorem prime_55213 : Nat.Prime 55213 := prime_of_valid (c := cert_55213) (by decide)
theorem prime_55217 : Nat.Prime 55217 := prime_of_valid (c := cert_55217) (by decide)
theorem prime_55219 : Nat.Prime 55219 := prime_of_valid (c := cert_55219) (by decide)
theorem prime_55229 : Nat.Prime 55229 := prime_of_valid (c := cert_55229) (by decide)
theorem prime_55243 : Nat.Prime 55243 := prime_of_valid (c := cert_55243) (by decide)
theorem prime_55249 : Nat.Prime 55249 := prime_of_valid (c := cert_55249) (by decide)
theorem prime_55259 : Nat.Prime 55259 := prime_of_valid (c := cert_55259) (by decide)
theorem prime_55313 : Nat.Prime 55313 := prime_of_valid (c := cert_55313) (by decide)
theorem prime_55331 : Nat.Prime 55331 := prime_of_valid (c := cert_55331) (by decide)
theorem prime_55337 : Nat.Prime 55337 := prime_of_valid (c := cert_55337) (by decide)
theorem prime_55339 : Nat.Prime 55339 := prime_of_valid (c := cert_55339) (by decide)
theorem prime_55343 : Nat.Prime 55343 := prime_of_valid (c := cert_55343) (by decide)
theorem prime_55351 : Nat.Prime 55351 := prime_of_valid (c := cert_55351) (by decide)
theorem prime_55373 : Nat.Prime 55373 := prime_of_valid (c := cert_55373) (by decide)
theorem prime_55381 : Nat.Prime 55381 := prime_of_valid (c := cert_55381) (by decide)
theorem prime_55399 : Nat.Prime 55399 := prime_of_valid (c := cert_55399) (by decide)
theorem prime_55411 : Nat.Prime 55411 := prime_of_valid (c := cert_55411) (by decide)
theorem prime_55439 : Nat.Prime 55439 := prime_of_valid (c := cert_55439) (by decide)
theorem prime_55441 : Nat.Prime 55441 := prime_of_valid (c := cert_55441) (by decide)
theorem prime_55457 : Nat.Prime 55457 := prime_of_valid (c := cert_55457) (by decide)
theorem prime_55469 : Nat.Prime 55469 := prime_of_valid (c := cert_55469) (by decide)
theorem prime_55487 : Nat.Prime 55487 := prime_of_valid (c := cert_55487) (by decide)
theorem prime_55501 : Nat.Prime 55501 := prime_of_valid (c := cert_55501) (by decide)
theorem prime_55511 : Nat.Prime 55511 := prime_of_valid (c := cert_55511) (by decide)
theorem prime_55541 : Nat.Prime 55541 := prime_of_valid (c := cert_55541) (by decide)
theorem prime_55547 : Nat.Prime 55547 := prime_of_valid (c := cert_55547) (by decide)
theorem prime_55579 : Nat.Prime 55579 := prime_of_valid (c := cert_55579) (by decide)
theorem prime_55589 : Nat.Prime 55589 := prime_of_valid (c := cert_55589) (by decide)
theorem prime_55603 : Nat.Prime 55603 := prime_of_valid (c := cert_55603) (by decide)
theorem prime_55609 : Nat.Prime 55609 := prime_of_valid (c := cert_55609) (by decide)
theorem prime_55619 : Nat.Prime 55619 := prime_of_valid (c := cert_55619) (by decide)
theorem prime_55621 : Nat.Prime 55621 := prime_of_valid (c := cert_55621) (by decide)
theorem prime_55631 : Nat.Prime 55631 := prime_of_valid (c := cert_55631) (by decide)
theorem prime_55633 : Nat.Prime 55633 := prime_of_valid (c := cert_55633) (by decide)
theorem prime_55639 : Nat.Prime 55639 := prime_of_valid (c := cert_55639) (by decide)
theorem prime_55661 : Nat.Prime 55661 := prime_of_valid (c := cert_55661) (by decide)
theorem prime_55663 : Nat.Prime 55663 := prime_of_valid (c := cert_55663) (by decide)
theorem prime_55667 : Nat.Prime 55667 := prime_of_valid (c := cert_55667) (by decide)
theorem prime_55673 : Nat.Prime 55673 := prime_of_valid (c := cert_55673) (by decide)
theorem prime_55681 : Nat.Prime 55681 := prime_of_valid (c := cert_55681) (by decide)
theorem prime_55697 : Nat.Prime 55697 := prime_of_valid (c := cert_55697) (by decide)
theorem prime_55711 : Nat.Prime 55711 := prime_of_valid (c := cert_55711) (by decide)
theorem prime_55717 : Nat.Prime 55717 := prime_of_valid (c := cert_55717) (by decide)
theorem prime_55721 : Nat.Prime 55721 := prime_of_valid (c := cert_55721) (by decide)
theorem prime_55733 : Nat.Prime 55733 := prime_of_valid (c := cert_55733) (by decide)
theorem prime_55763 : Nat.Prime 55763 := prime_of_valid (c := cert_55763) (by decide)
theorem prime_55787 : Nat.Prime 55787 := prime_of_valid (c := cert_55787) (by decide)
theorem prime_55793 : Nat.Prime 55793 := prime_of_valid (c := cert_55793) (by decide)
theorem prime_55799 : Nat.Prime 55799 := prime_of_valid (c := cert_55799) (by decide)
theorem prime_55807 : Nat.Prime 55807 := prime_of_valid (c := cert_55807) (by decide)
theorem prime_55813 : Nat.Prime 55813 := prime_of_valid (c := cert_55813) (by decide)
theorem prime_55819 : Nat.Prime 55819 := prime_of_valid (c := cert_55819) (by decide)
theorem prime_55823 : Nat.Prime 55823 := prime_of_valid (c := cert_55823) (by decide)
theorem prime_55829 : Nat.Prime 55829 := prime_of_valid (c := cert_55829) (by decide)
theorem prime_55843 : Nat.Prime 55843 := prime_of_valid (c := cert_55843) (by decide)
theorem prime_55849 : Nat.Prime 55849 := prime_of_valid (c := cert_55849) (by decide)
theorem prime_55871 : Nat.Prime 55871 := prime_of_valid (c := cert_55871) (by decide)
theorem prime_55889 : Nat.Prime 55889 := prime_of_valid (c := cert_55889) (by decide)
theorem prime_55897 : Nat.Prime 55897 := prime_of_valid (c := cert_55897) (by decide)
theorem prime_55901 : Nat.Prime 55901 := prime_of_valid (c := cert_55901) (by decide)
theorem prime_55903 : Nat.Prime 55903 := prime_of_valid (c := cert_55903) (by decide)
theorem prime_55921 : Nat.Prime 55921 := prime_of_valid (c := cert_55921) (by decide)
theorem prime_55927 : Nat.Prime 55927 := prime_of_valid (c := cert_55927) (by decide)
theorem prime_55931 : Nat.Prime 55931 := prime_of_valid (c := cert_55931) (by decide)
theorem prime_55933 : Nat.Prime 55933 := prime_of_valid (c := cert_55933) (by decide)
theorem prime_55967 : Nat.Prime 55967 := prime_of_valid (c := cert_55967) (by decide)
theorem prime_56003 : Nat.Prime 56003 := prime_of_valid (c := cert_56003) (by decide)
theorem prime_56009 : Nat.Prime 56009 := prime_of_valid (c := cert_56009) (by decide)
theorem prime_56039 : Nat.Prime 56039 := prime_of_valid (c := cert_56039) (by decide)
theorem prime_56041 : Nat.Prime 56041 := prime_of_valid (c := cert_56041) (by decide)
theorem prime_56053 : Nat.Prime 56053 := prime_of_valid (c := cert_56053) (by decide)
theorem prime_56081 : Nat.Prime 56081 := prime_of_valid (c := cert_56081) (by decide)
theorem prime_56087 : Nat.Prime 56087 := prime_of_valid (c := cert_56087) (by decide)
theorem prime_56093 : Nat.Prime 56093 := prime_of_valid (c := cert_56093) (by decide)
theorem prime_56099 : Nat.Prime 56099 := prime_of_valid (c := cert_56099) (by decide)
theorem prime_56101 : Nat.Prime 56101 := prime_of_valid (c := cert_56101) (by decide)
theorem prime_56113 : Nat.Prime 56113 := prime_of_valid (c := cert_56113) (by decide)
theorem prime_56123 : Nat.Prime 56123 := prime_of_valid (c := cert_56123) (by decide)
theorem prime_56131 : Nat.Prime 56131 := prime_of_valid (c := cert_56131) (by decide)
theorem prime_56149 : Nat.Prime 56149 := prime_of_valid (c := cert_56149) (by decide)
theorem prime_56167 : Nat.Prime 56167 := prime_of_valid (c := cert_56167) (by decide)
theorem prime_56171 : Nat.Prime 56171 := prime_of_valid (c := cert_56171) (by decide)
theorem prime_56179 : Nat.Prime 56179 := prime_of_valid (c := cert_56179) (by decide)
theorem prime_56197 : Nat.Prime 56197 := prime_of_valid (c := cert_56197) (by decide)
theorem prime_56207 : Nat.Prime 56207 := prime_of_valid (c := cert_56207) (by decide)
theorem prime_56209 : Nat.Prime 56209 := prime_of_valid (c := cert_56209) (by decide)
theorem prime_56237 : Nat.Prime 56237 := prime_of_valid (c := cert_56237) (by decide)
theorem prime_56239 : Nat.Prime 56239 := prime_of_valid (c := cert_56239) (by decide)
theorem prime_56249 : Nat.Prime 56249 := prime_of_valid (c := cert_56249) (by decide)
theorem prime_56263 : Nat.Prime 56263 := prime_of_valid (c := cert_56263) (by decide)
theorem prime_56267 : Nat.Prime 56267 := prime_of_valid (c := cert_56267) (by decide)
theorem prime_56269 : Nat.Prime 56269 := prime_of_valid (c := cert_56269) (by decide)
theorem prime_56299 : Nat.Prime 56299 := prime_of_valid (c := cert_56299) (by decide)
theorem prime_56311 : Nat.Prime 56311 := prime_of_valid (c := cert_56311) (by decide)
theorem prime_56333 : Nat.Prime 56333 := prime_of_valid (c := cert_56333) (by decide)
theorem prime_56369 : Nat.Prime 56369 := prime_of_valid (c := cert_56369) (by decide)
theorem prime_56377 : Nat.Prime 56377 := prime_of_valid (c := cert_56377) (by decide)
theorem prime_56383 : Nat.Prime 56383 := prime_of_valid (c := cert_56383) (by decide)
theorem prime_56393 : Nat.Prime 56393 := prime_of_valid (c := cert_56393) (by decide)
theorem prime_56401 : Nat.Prime 56401 := prime_of_valid (c := cert_56401) (by decide)
theorem prime_56417 : Nat.Prime 56417 := prime_of_valid (c := cert_56417) (by decide)
theorem prime_56437 : Nat.Prime 56437 := prime_of_valid (c := cert_56437) (by decide)
theorem prime_56443 : Nat.Prime 56443 := prime_of_valid (c := cert_56443) (by decide)
theorem prime_56453 : Nat.Prime 56453 := prime_of_valid (c := cert_56453) (by decide)
theorem prime_56467 : Nat.Prime 56467 := prime_of_valid (c := cert_56467) (by decide)
theorem prime_56473 : Nat.Prime 56473 := prime_of_valid (c := cert_56473) (by decide)
theorem prime_56477 : Nat.Prime 56477 := prime_of_valid (c := cert_56477) (by decide)
theorem prime_56479 : Nat.Prime 56479 := prime_of_valid (c := cert_56479) (by decide)
theorem prime_56501 : Nat.Prime 56501 := prime_of_valid (c := cert_56501) (by decide)
theorem prime_56503 : Nat.Prime 56503 := prime_of_valid (c := cert_56503) (by decide)
theorem prime_56509 : Nat.Prime 56509 := prime_of_valid (c := cert_56509) (by decide)
theorem prime_56519 : Nat.Prime 56519 := prime_of_valid (c := cert_56519) (by decide)
theorem prime_56531 : Nat.Prime 56531 := prime_of_valid (c := cert_56531) (by decide)
theorem prime_56533 : Nat.Prime 56533 := prime_of_valid (c := cert_56533) (by decide)
theorem prime_56543 : Nat.Prime 56543 := prime_of_valid (c := cert_56543) (by decide)
theorem prime_56569 : Nat.Prime 56569 := prime_of_valid (c := cert_56569) (by decide)
theorem prime_56591 : Nat.Prime 56591 := prime_of_valid (c := cert_56591) (by decide)
theorem prime_56597 : Nat.Prime 56597 := prime_of_valid (c := cert_56597) (by decide)
theorem prime_56611 : Nat.Prime 56611 := prime_of_valid (c := cert_56611) (by decide)
theorem prime_56633 : Nat.Prime 56633 := prime_of_valid (c := cert_56633) (by decide)
theorem prime_56659 : Nat.Prime 56659 := prime_of_valid (c := cert_56659) (by decide)
theorem prime_56663 : Nat.Prime 56663 := prime_of_valid (c := cert_56663) (by decide)
theorem prime_56671 : Nat.Prime 56671 := prime_of_valid (c := cert_56671) (by decide)
theorem prime_56681 : Nat.Prime 56681 := prime_of_valid (c := cert_56681) (by decide)
theorem prime_56687 : Nat.Prime 56687 := prime_of_valid (c := cert_56687) (by decide)
theorem prime_56701 : Nat.Prime 56701 := prime_of_valid (c := cert_56701) (by decide)
theorem prime_56711 : Nat.Prime 56711 := prime_of_valid (c := cert_56711) (by decide)
theorem prime_56713 : Nat.Prime 56713 := prime_of_valid (c := cert_56713) (by decide)
theorem prime_56731 : Nat.Prime 56731 := prime_of_valid (c := cert_56731) (by decide)
theorem prime_56747 : Nat.Prime 56747 := prime_of_valid (c := cert_56747) (by decide)
theorem prime_56767 : Nat.Prime 56767 := prime_of_valid (c := cert_56767) (by decide)
theorem prime_56773 : Nat.Prime 56773 := prime_of_valid (c := cert_56773) (by decide)
theorem prime_56779 : Nat.Prime 56779 := prime_of_valid (c := cert_56779) (by decide)
theorem prime_56783 : Nat.Prime 56783 := prime_of_valid (c := cert_56783) (by decide)
theorem prime_56807 : Nat.Prime 56807 := prime_of_valid (c := cert_56807) (by decide)
theorem prime_56809 : Nat.Prime 56809 := prime_of_valid (c := cert_56809) (by decide)
theorem prime_56813 : Nat.Prime 56813 := prime_of_valid (c := cert_56813) (by decide)
theorem prime_56821 : Nat.Prime 56821 := prime_of_valid (c := cert_56821) (by decide)
theorem prime_56827 : Nat.Prime 56827 := prime_of_valid (c := cert_56827) (by decide)
theorem prime_56843 : Nat.Prime 56843 := prime_of_valid (c := cert_56843) (by decide)
theorem prime_56873 : Nat.Prime 56873 := prime_of_valid (c := cert_56873) (by decide)
theorem prime_56891 : Nat.Prime 56891 := prime_of_valid (c := cert_56891) (by decide)
theorem prime_56893 : Nat.Prime 56893 := prime_of_valid (c := cert_56893) (by decide)
theorem prime_56897 : Nat.Prime 56897 := prime_of_valid (c := cert_56897) (by decide)
theorem prime_56909 : Nat.Prime 56909 := prime_of_valid (c := cert_56909) (by decide)
theorem prime_56911 : Nat.Prime 56911 := prime_of_valid (c := cert_56911) (by decide)
theorem prime_56921 : Nat.Prime 56921 := prime_of_valid (c := cert_56921) (by decide)
theorem prime_56923 : Nat.Prime 56923 := prime_of_valid (c := cert_56923) (by decide)
theorem prime_56929 : Nat.Prime 56929 := prime_of_valid (c := cert_56929) (by decide)
theorem prime_56941 : Nat.Prime 56941 := prime_of_valid (c := cert_56941) (by decide)
theorem prime_56951 : Nat.Prime 56951 := prime_of_valid (c := cert_56951) (by decide)
theorem prime_56957 : Nat.Prime 56957 := prime_of_valid (c := cert_56957) (by decide)
theorem prime_56963 : Nat.Prime 56963 := prime_of_valid (c := cert_56963) (by decide)
theorem prime_56983 : Nat.Prime 56983 := prime_of_valid (c := cert_56983) (by decide)
theorem prime_56989 : Nat.Prime 56989 := prime_of_valid (c := cert_56989) (by decide)
theorem prime_56993 : Nat.Prime 56993 := prime_of_valid (c := cert_56993) (by decide)
theorem prime_56999 : Nat.Prime 56999 := prime_of_valid (c := cert_56999) (by decide)
theorem prime_57037 : Nat.Prime 57037 := prime_of_valid (c := cert_57037) (by decide)
theorem prime_57041 : Nat.Prime 57041 := prime_of_valid (c := cert_57041) (by decide)
theorem prime_57047 : Nat.Prime 57047 := prime_of_valid (c := cert_57047) (by decide)
theorem prime_57059 : Nat.Prime 57059 := prime_of_valid (c := cert_57059) (by decide)
theorem prime_57097 : Nat.Prime 57097 := prime_of_valid (c := cert_57097) (by decide)
theorem prime_57107 : Nat.Prime 57107 := prime_of_valid (c := cert_57107) (by decide)
theorem prime_57131 : Nat.Prime 57131 := prime_of_valid (c := cert_57131) (by decide)
theorem prime_57139 : Nat.Prime 57139 := prime_of_valid (c := cert_57139) (by decide)
theorem prime_57143 : Nat.Prime 57143 := prime_of_valid (c := cert_57143) (by decide)
theorem prime_57149 : Nat.Prime 57149 := prime_of_valid (c := cert_57149) (by decide)
theorem prime_57163 : Nat.Prime 57163 := prime_of_valid (c := cert_57163) (by decide)
theorem prime_57179 : Nat.Prime 57179 := prime_of_valid (c := cert_57179) (by decide)
theorem prime_57191 : Nat.Prime 57191 := prime_of_valid (c := cert_57191) (by decide)
theorem prime_57193 : Nat.Prime 57193 := prime_of_valid (c := cert_57193) (by decide)
theorem prime_57203 : Nat.Prime 57203 := prime_of_valid (c := cert_57203) (by decide)
theorem prime_57221 : Nat.Prime 57221 := prime_of_valid (c := cert_57221) (by decide)
theorem prime_57241 : Nat.Prime 57241 := prime_of_valid (c := cert_57241) (by decide)
theorem prime_57251 : Nat.Prime 57251 := prime_of_valid (c := cert_57251) (by decide)
theorem prime_57259 : Nat.Prime 57259 := prime_of_valid (c := cert_57259) (by decide)
theorem prime_57269 : Nat.Prime 57269 := prime_of_valid (c := cert_57269) (by decide)
theorem prime_57271 : Nat.Prime 57271 := prime_of_valid (c := cert_57271) (by decide)
theorem prime_57283 : Nat.Prime 57283 := prime_of_valid (c := cert_57283) (by decide)
theorem prime_57287 : Nat.Prime 57287 := prime_of_valid (c := cert_57287) (by decide)
theorem prime_57329 : Nat.Prime 57329 := prime_of_valid (c := cert_57329) (by decide)
theorem prime_57347 : Nat.Prime 57347 := prime_of_valid (c := cert_57347) (by decide)
theorem prime_57349 : Nat.Prime 57349 := prime_of_valid (c := cert_57349) (by decide)
theorem prime_57367 : Nat.Prime 57367 := prime_of_valid (c := cert_57367) (by decide)
theorem prime_57373 : Nat.Prime 57373 := prime_of_valid (c := cert_57373) (by decide)
theorem prime_57383 : Nat.Prime 57383 := prime_of_valid (c := cert_57383) (by decide)
theorem prime_57389 : Nat.Prime 57389 := prime_of_valid (c := cert_57389) (by decide)
theorem prime_57397 : Nat.Prime 57397 := prime_of_valid (c := cert_57397) (by decide)
theorem prime_57413 : Nat.Prime 57413 := prime_of_valid (c := cert_57413) (by decide)
theorem prime_57427 : Nat.Prime 57427 := prime_of_valid (c := cert_57427) (by decide)
theorem prime_57457 : Nat.Prime 57457 := prime_of_valid (c := cert_57457) (by decide)
theorem prime_57467 : Nat.Prime 57467 := prime_of_valid (c := cert_57467) (by decide)
theorem prime_57487 : Nat.Prime 57487 := prime_of_valid (c := cert_57487) (by decide)
theorem prime_57493 : Nat.Prime 57493 := prime_of_valid (c := cert_57493) (by decide)
theorem prime_57503 : Nat.Prime 57503 := prime_of_valid (c := cert_57503) (by decide)
theorem prime_57527 : Nat.Prime 57527 := prime_of_valid (c := cert_57527) (by decide)
theorem prime_57529 : Nat.Prime 57529 := prime_of_valid (c := cert_57529) (by decide)
theorem prime_57557 : Nat.Prime 57557 := prime_of_valid (c := cert_57557) (by decide)
theorem prime_57559 : Nat.Prime 57559 := prime_of_valid (c := cert_57559) (by decide)
theorem prime_57571 : Nat.Prime 57571 := prime_of_valid (c := cert_57571) (by decide)
theorem prime_57587 : Nat.Prime 57587 := prime_of_valid (c := cert_57587) (by decide)
theorem prime_57593 : Nat.Prime 57593 := prime_of_valid (c := cert_57593) (by decide)
theorem prime_57601 : Nat.Prime 57601 := prime_of_valid (c := cert_57601) (by decide)
theorem prime_57637 : Nat.Prime 57637 := prime_of_valid (c := cert_57637) (by decide)
theorem prime_57641 : Nat.Prime 57641 := prime_of_valid (c := cert_57641) (by decide)
theorem prime_57649 : Nat.Prime 57649 := prime_of_valid (c := cert_57649) (by decide)
theorem prime_57653 : Nat.Prime 57653 := prime_of_valid (c := cert_57653) (by decide)
theorem prime_57667 : Nat.Prime 57667 := prime_of_valid (c := cert_57667) (by decide)
theorem prime_57679 : Nat.Prime 57679 := prime_of_valid (c := cert_57679) (by decide)
theorem prime_57689 : Nat.Prime 57689 := prime_of_valid (c := cert_57689) (by decide)
theorem prime_57697 : Nat.Prime 57697 := prime_of_valid (c := cert_57697) (by decide)
theorem prime_57709 : Nat.Prime 57709 := prime_of_valid (c := cert_57709) (by decide)
theorem prime_57713 : Nat.Prime 57713 := prime_of_valid (c := cert_57713) (by decide)
theorem prime_57719 : Nat.Prime 57719 := prime_of_valid (c := cert_57719) (by decide)
theorem prime_57727 : Nat.Prime 57727 := prime_of_valid (c := cert_57727) (by decide)
theorem prime_57737 : Nat.Prime 57737 := prime_of_valid (c := cert_57737) (by decide)
theorem prime_57751 : Nat.Prime 57751 := prime_of_valid (c := cert_57751) (by decide)
theorem prime_57773 : Nat.Prime 57773 := prime_of_valid (c := cert_57773) (by decide)
theorem prime_57781 : Nat.Prime 57781 := prime_of_valid (c := cert_57781) (by decide)
theorem prime_57787 : Nat.Prime 57787 := prime_of_valid (c := cert_57787) (by decide)
theorem prime_57791 : Nat.Prime 57791 := prime_of_valid (c := cert_57791) (by decide)
theorem prime_57793 : Nat.Prime 57793 := prime_of_valid (c := cert_57793) (by decide)
theorem prime_57809 : Nat.Prime 57809 := prime_of_valid (c := cert_57809) (by decide)
theorem prime_57829 : Nat.Prime 57829 := prime_of_valid (c := cert_57829) (by decide)
theorem prime_57839 : Nat.Prime 57839 := prime_of_valid (c := cert_57839) (by decide)
theorem prime_57847 : Nat.Prime 57847 := prime_of_valid (c := cert_57847) (by decide)
theorem prime_57853 : Nat.Prime 57853 := prime_of_valid (c := cert_57853) (by decide)
theorem prime_57881 : Nat.Prime 57881 := prime_of_valid (c := cert_57881) (by decide)
theorem prime_57899 : Nat.Prime 57899 := prime_of_valid (c := cert_57899) (by decide)
theorem prime_57901 : Nat.Prime 57901 := prime_of_valid (c := cert_57901) (by decide)
theorem prime_57917 : Nat.Prime 57917 := prime_of_valid (c := cert_57917) (by decide)
theorem prime_57923 : Nat.Prime 57923 := prime_of_valid (c := cert_57923) (by decide)
theorem prime_57943 : Nat.Prime 57943 := prime_of_valid (c := cert_57943) (by decide)
theorem prime_57947 : Nat.Prime 57947 := prime_of_valid (c := cert_57947) (by decide)
theorem prime_57973 : Nat.Prime 57973 := prime_of_valid (c := cert_57973) (by decide)
theorem prime_57977 : Nat.Prime 57977 := prime_of_valid (c := cert_57977) (by decide)
theorem prime_57991 : Nat.Prime 57991 := prime_of_valid (c := cert_57991) (by decide)
theorem prime_58013 : Nat.Prime 58013 := prime_of_valid (c := cert_58013) (by decide)
theorem prime_58027 : Nat.Prime 58027 := prime_of_valid (c := cert_58027) (by decide)
theorem prime_58031 : Nat.Prime 58031 := prime_of_valid (c := cert_58031) (by decide)
theorem prime_58043 : Nat.Prime 58043 := prime_of_valid (c := cert_58043) (by decide)
theorem prime_58049 : Nat.Prime 58049 := prime_of_valid (c := cert_58049) (by decide)
theorem prime_58057 : Nat.Prime 58057 := prime_of_valid (c := cert_58057) (by decide)
theorem prime_58061 : Nat.Prime 58061 := prime_of_valid (c := cert_58061) (by decide)
theorem prime_58067 : Nat.Prime 58067 := prime_of_valid (c := cert_58067) (by decide)
theorem prime_58073 : Nat.Prime 58073 := prime_of_valid (c := cert_58073) (by decide)
theorem prime_58109 : Nat.Prime 58109 := prime_of_valid (c := cert_58109) (by decide)
theorem prime_58111 : Nat.Prime 58111 := prime_of_valid (c := cert_58111) (by decide)
theorem prime_58129 : Nat.Prime 58129 := prime_of_valid (c := cert_58129) (by decide)
theorem prime_58147 : Nat.Prime 58147 := prime_of_valid (c := cert_58147) (by decide)
theorem prime_58151 : Nat.Prime 58151 := prime_of_valid (c := cert_58151) (by decide)
theorem prime_58153 : Nat.Prime 58153 := prime_of_valid (c := cert_58153) (by decide)
theorem prime_58169 : Nat.Prime 58169 := prime_of_valid (c := cert_58169) (by decide)
theorem prime_58171 : Nat.Prime 58171 := prime_of_valid (c := cert_58171) (by decide)
theorem prime_58189 : Nat.Prime 58189 := prime_of_valid (c := cert_58189) (by decide)
theorem prime_58193 : Nat.Prime 58193 := prime_of_valid (c := cert_58193) (by decide)
theorem prime_58207 : Nat.Prime 58207 := prime_of_valid (c := cert_58207) (by decide)
theorem prime_58211 : Nat.Prime 58211 := prime_of_valid (c := cert_58211) (by decide)
theorem prime_58217 : Nat.Prime 58217 := prime_of_valid (c := cert_58217) (by decide)
theorem prime_58231 : Nat.Prime 58231 := prime_of_valid (c := cert_58231) (by decide)
theorem prime_58237 : Nat.Prime 58237 := prime_of_valid (c := cert_58237) (by decide)
theorem prime_58243 : Nat.Prime 58243 := prime_of_valid (c := cert_58243) (by decide)
theorem prime_58271 : Nat.Prime 58271 := prime_of_valid (c := cert_58271) (by decide)
theorem prime_58309 : Nat.Prime 58309 := prime_of_valid (c := cert_58309) (by decide)
theorem prime_58313 : Nat.Prime 58313 := prime_of_valid (c := cert_58313) (by decide)
theorem prime_58321 : Nat.Prime 58321 := prime_of_valid (c := cert_58321) (by decide)
theorem prime_58337 : Nat.Prime 58337 := prime_of_valid (c := cert_58337) (by decide)
theorem prime_58363 : Nat.Prime 58363 := prime_of_valid (c := cert_58363) (by decide)
theorem prime_58369 : Nat.Prime 58369 := prime_of_valid (c := cert_58369) (by decide)
theorem prime_58379 : Nat.Prime 58379 := prime_of_valid (c := cert_58379) (by decide)
theorem prime_58391 : Nat.Prime 58391 := prime_of_valid (c := cert_58391) (by decide)
theorem prime_58393 : Nat.Prime 58393 := prime_of_valid (c := cert_58393) (by decide)
theorem prime_58403 : Nat.Prime 58403 := prime_of_valid (c := cert_58403) (by decide)
theorem prime_58417 : Nat.Prime 58417 := prime_of_valid (c := cert_58417) (by decide)
theorem prime_58427 : Nat.Prime 58427 := prime_of_valid (c := cert_58427) (by decide)
theorem prime_58439 : Nat.Prime 58439 := prime_of_valid (c := cert_58439) (by decide)
theorem prime_58441 : Nat.Prime 58441 := prime_of_valid (c := cert_58441) (by decide)
theorem prime_58451 : Nat.Prime 58451 := prime_of_valid (c := cert_58451) (by decide)
theorem prime_58453 : Nat.Prime 58453 := prime_of_valid (c := cert_58453) (by decide)
theorem prime_58477 : Nat.Prime 58477 := prime_of_valid (c := cert_58477) (by decide)
theorem prime_58481 : Nat.Prime 58481 := prime_of_valid (c := cert_58481) (by decide)
theorem prime_58511 : Nat.Prime 58511 := prime_of_valid (c := cert_58511) (by decide)
theorem prime_58537 : Nat.Prime 58537 := prime_of_valid (c := cert_58537) (by decide)
theorem prime_58543 : Nat.Prime 58543 := prime_of_valid (c := cert_58543) (by decide)
theorem prime_58549 : Nat.Prime 58549 := prime_of_valid (c := cert_58549) (by decide)
theorem prime_58567 : Nat.Prime 58567 := prime_of_valid (c := cert_58567) (by decide)
theorem prime_58579 : Nat.Prime 58579 := prime_of_valid (c := cert_58579) (by decide)
theorem prime_58601 : Nat.Prime 58601 := prime_of_valid (c := cert_58601) (by decide)
theorem prime_58603 : Nat.Prime 58603 := prime_of_valid (c := cert_58603) (by decide)
theorem prime_58613 : Nat.Prime 58613 := prime_of_valid (c := cert_58613) (by decide)
theorem prime_58631 : Nat.Prime 58631 := prime_of_valid (c := cert_58631) (by decide)
theorem prime_58657 : Nat.Prime 58657 := prime_of_valid (c := cert_58657) (by decide)
theorem prime_58661 : Nat.Prime 58661 := prime_of_valid (c := cert_58661) (by decide)
theorem prime_58679 : Nat.Prime 58679 := prime_of_valid (c := cert_58679) (by decide)
theorem prime_58687 : Nat.Prime 58687 := prime_of_valid (c := cert_58687) (by decide)
theorem prime_58693 : Nat.Prime 58693 := prime_of_valid (c := cert_58693) (by decide)
theorem prime_58699 : Nat.Prime 58699 := prime_of_valid (c := cert_58699) (by decide)
theorem prime_58711 : Nat.Prime 58711 := prime_of_valid (c := cert_58711) (by decide)
theorem prime_58727 : Nat.Prime 58727 := prime_of_valid (c := cert_58727) (by decide)
theorem prime_58733 : Nat.Prime 58733 := prime_of_valid (c := cert_58733) (by decide)
theorem prime_58757 : Nat.Prime 58757 := prime_of_valid (c := cert_58757) (by decide)
theorem prime_58763 : Nat.Prime 58763 := prime_of_valid (c := cert_58763) (by decide)
theorem prime_58771 : Nat.Prime 58771 := prime_of_valid (c := cert_58771) (by decide)
theorem prime_58787 : Nat.Prime 58787 := prime_of_valid (c := cert_58787) (by decide)
theorem prime_58789 : Nat.Prime 58789 := prime_of_valid (c := cert_58789) (by decide)
theorem prime_58831 : Nat.Prime 58831 := prime_of_valid (c := cert_58831) (by decide)
theorem prime_58889 : Nat.Prime 58889 := prime_of_valid (c := cert_58889) (by decide)
theorem prime_58901 : Nat.Prime 58901 := prime_of_valid (c := cert_58901) (by decide)
theorem prime_58907 : Nat.Prime 58907 := prime_of_valid (c := cert_58907) (by decide)
theorem prime_58909 : Nat.Prime 58909 := prime_of_valid (c := cert_58909) (by decide)
theorem prime_58921 : Nat.Prime 58921 := prime_of_valid (c := cert_58921) (by decide)
theorem prime_58937 : Nat.Prime 58937 := prime_of_valid (c := cert_58937) (by decide)
theorem prime_58943 : Nat.Prime 58943 := prime_of_valid (c := cert_58943) (by decide)
theorem prime_58963 : Nat.Prime 58963 := prime_of_valid (c := cert_58963) (by decide)
theorem prime_58967 : Nat.Prime 58967 := prime_of_valid (c := cert_58967) (by decide)
theorem prime_58979 : Nat.Prime 58979 := prime_of_valid (c := cert_58979) (by decide)
theorem prime_58991 : Nat.Prime 58991 := prime_of_valid (c := cert_58991) (by decide)
theorem prime_58997 : Nat.Prime 58997 := prime_of_valid (c := cert_58997) (by decide)
theorem prime_59009 : Nat.Prime 59009 := prime_of_valid (c := cert_59009) (by decide)
theorem prime_59021 : Nat.Prime 59021 := prime_of_valid (c := cert_59021) (by decide)
theorem prime_59023 : Nat.Prime 59023 := prime_of_valid (c := cert_59023) (by decide)
theorem prime_59029 : Nat.Prime 59029 := prime_of_valid (c := cert_59029) (by decide)
theorem prime_59051 : Nat.Prime 59051 := prime_of_valid (c := cert_59051) (by decide)
theorem prime_59053 : Nat.Prime 59053 := prime_of_valid (c := cert_59053) (by decide)
theorem prime_59063 : Nat.Prime 59063 := prime_of_valid (c := cert_59063) (by decide)
theorem prime_59069 : Nat.Prime 59069 := prime_of_valid (c := cert_59069) (by decide)
theorem prime_59077 : Nat.Prime 59077 := prime_of_valid (c := cert_59077) (by decide)
theorem prime_59083 : Nat.Prime 59083 := prime_of_valid (c := cert_59083) (by decide)
theorem prime_59093 : Nat.Prime 59093 := prime_of_valid (c := cert_59093) (by decide)
theorem prime_59107 : Nat.Prime 59107 := prime_of_valid (c := cert_59107) (by decide)
theorem prime_59113 : Nat.Prime 59113 := prime_of_valid (c := cert_59113) (by decide)
theorem prime_59119 : Nat.Prime 59119 := prime_of_valid (c := cert_59119) (by decide)
theorem prime_59123 : Nat.Prime 59123 := prime_of_valid (c := cert_59123) (by decide)
theorem prime_59141 : Nat.Prime 59141 := prime_of_valid (c := cert_59141) (by decide)
theorem prime_59149 : Nat.Prime 59149 := prime_of_valid (c := cert_59149) (by decide)
theorem prime_59183 : Nat.Prime 59183 := prime_of_valid (c := cert_59183) (by decide)
theorem prime_59207 : Nat.Prime 59207 := prime_of_valid (c := cert_59207) (by decide)
theorem prime_59209 : Nat.Prime 59209 := prime_of_valid (c := cert_59209) (by decide)
theorem prime_59219 : Nat.Prime 59219 := prime_of_valid (c := cert_59219) (by decide)
theorem prime_59221 : Nat.Prime 59221 := prime_of_valid (c := cert_59221) (by decide)
theorem prime_59233 : Nat.Prime 59233 := prime_of_valid (c := cert_59233) (by decide)
theorem prime_59239 : Nat.Prime 59239 := prime_of_valid (c := cert_59239) (by decide)
theorem prime_59243 : Nat.Prime 59243 := prime_of_valid (c := cert_59243) (by decide)
theorem prime_59263 : Nat.Prime 59263 := prime_of_valid (c := cert_59263) (by decide)
theorem prime_59333 : Nat.Prime 59333 := prime_of_valid (c := cert_59333) (by decide)
theorem prime_59341 : Nat.Prime 59341 := prime_of_valid (c := cert_59341) (by decide)
theorem prime_59351 : Nat.Prime 59351 := prime_of_valid (c := cert_59351) (by decide)
theorem prime_59357 : Nat.Prime 59357 := prime_of_valid (c := cert_59357) (by decide)
theorem prime_59359 : Nat.Prime 59359 := prime_of_valid (c := cert_59359) (by decide)
theorem prime_59369 : Nat.Prime 59369 := prime_of_valid (c := cert_59369) (by decide)
theorem prime_59387 : Nat.Prime 59387 := prime_of_valid (c := cert_59387) (by decide)
theorem prime_59393 : Nat.Prime 59393 := prime_of_valid (c := cert_59393) (by decide)
theorem prime_59399 : Nat.Prime 59399 := prime_of_valid (c := cert_59399) (by decide)
theorem prime_59407 : Nat.Prime 59407 := prime_of_valid (c := cert_59407) (by decide)
theorem prime_59417 : Nat.Prime 59417 := prime_of_valid (c := cert_59417) (by decide)
theorem prime_59441 : Nat.Prime 59441 := prime_of_valid (c := cert_59441) (by decide)
theorem prime_59443 : Nat.Prime 59443 := prime_of_valid (c := cert_59443) (by decide)
theorem prime_59453 : Nat.Prime 59453 := prime_of_valid (c := cert_59453) (by decide)
theorem prime_59467 : Nat.Prime 59467 := prime_of_valid (c := cert_59467) (by decide)
theorem prime_59471 : Nat.Prime 59471 := prime_of_valid (c := cert_59471) (by decide)
theorem prime_59473 : Nat.Prime 59473 := prime_of_valid (c := cert_59473) (by decide)
theorem prime_59497 : Nat.Prime 59497 := prime_of_valid (c := cert_59497) (by decide)
theorem prime_59509 : Nat.Prime 59509 := prime_of_valid (c := cert_59509) (by decide)
theorem prime_59513 : Nat.Prime 59513 := prime_of_valid (c := cert_59513) (by decide)
theorem prime_59539 : Nat.Prime 59539 := prime_of_valid (c := cert_59539) (by decide)
theorem prime_59557 : Nat.Prime 59557 := prime_of_valid (c := cert_59557) (by decide)
theorem prime_59561 : Nat.Prime 59561 := prime_of_valid (c := cert_59561) (by decide)
theorem prime_59567 : Nat.Prime 59567 := prime_of_valid (c := cert_59567) (by decide)
theorem prime_59581 : Nat.Prime 59581 := prime_of_valid (c := cert_59581) (by decide)
theorem prime_59611 : Nat.Prime 59611 := prime_of_valid (c := cert_59611) (by decide)
theorem prime_59617 : Nat.Prime 59617 := prime_of_valid (c := cert_59617) (by decide)
theorem prime_59621 : Nat.Prime 59621 := prime_of_valid (c := cert_59621) (by decide)
theorem prime_59627 : Nat.Prime 59627 := prime_of_valid (c := cert_59627) (by decide)
theorem prime_59629 : Nat.Prime 59629 := prime_of_valid (c := cert_59629) (by decide)
theorem prime_59651 : Nat.Prime 59651 := prime_of_valid (c := cert_59651) (by decide)
theorem prime_59659 : Nat.Prime 59659 := prime_of_valid (c := cert_59659) (by decide)
theorem prime_59669 : Nat.Prime 59669 := prime_of_valid (c := cert_59669) (by decide)
theorem prime_59671 : Nat.Prime 59671 := prime_of_valid (c := cert_59671) (by decide)
theorem prime_59693 : Nat.Prime 59693 := prime_of_valid (c := cert_59693) (by decide)
theorem prime_59699 : Nat.Prime 59699 := prime_of_valid (c := cert_59699) (by decide)
theorem prime_59707 : Nat.Prime 59707 := prime_of_valid (c := cert_59707) (by decide)
theorem prime_59723 : Nat.Prime 59723 := prime_of_valid (c := cert_59723) (by decide)
theorem prime_59729 : Nat.Prime 59729 := prime_of_valid (c := cert_59729) (by decide)
theorem prime_59743 : Nat.Prime 59743 := prime_of_valid (c := cert_59743) (by decide)
theorem prime_59747 : Nat.Prime 59747 := prime_of_valid (c := cert_59747) (by decide)
theorem prime_59753 : Nat.Prime 59753 := prime_of_valid (c := cert_59753) (by decide)
theorem prime_59771 : Nat.Prime 59771 := prime_of_valid (c := cert_59771) (by decide)
theorem prime_59779 : Nat.Prime 59779 := prime_of_valid (c := cert_59779) (by decide)
theorem prime_59791 : Nat.Prime 59791 := prime_of_valid (c := cert_59791) (by decide)
theorem prime_59797 : Nat.Prime 59797 := prime_of_valid (c := cert_59797) (by decide)
theorem prime_59809 : Nat.Prime 59809 := prime_of_valid (c := cert_59809) (by decide)
theorem prime_59833 : Nat.Prime 59833 := prime_of_valid (c := cert_59833) (by decide)
theorem prime_59863 : Nat.Prime 59863 := prime_of_valid (c := cert_59863) (by decide)
theorem prime_59879 : Nat.Prime 59879 := prime_of_valid (c := cert_59879) (by decide)
theorem prime_59887 : Nat.Prime 59887 := prime_of_valid (c := cert_59887) (by decide)
theorem prime_59921 : Nat.Prime 59921 := prime_of_valid (c := cert_59921) (by decide)
theorem prime_59929 : Nat.Prime 59929 := prime_of_valid (c := cert_59929) (by decide)
theorem prime_59951 : Nat.Prime 59951 := prime_of_valid (c := cert_59951) (by decide)
theorem prime_59957 : Nat.Prime 59957 := prime_of_valid (c := cert_59957) (by decide)
theorem prime_59971 : Nat.Prime 59971 := prime_of_valid (c := cert_59971) (by decide)
theorem prime_59981 : Nat.Prime 59981 := prime_of_valid (c := cert_59981) (by decide)
theorem prime_59999 : Nat.Prime 59999 := prime_of_valid (c := cert_59999) (by decide)
theorem prime_60013 : Nat.Prime 60013 := prime_of_valid (c := cert_60013) (by decide)
theorem prime_60017 : Nat.Prime 60017 := prime_of_valid (c := cert_60017) (by decide)
theorem prime_60029 : Nat.Prime 60029 := prime_of_valid (c := cert_60029) (by decide)
theorem prime_60037 : Nat.Prime 60037 := prime_of_valid (c := cert_60037) (by decide)
theorem prime_60041 : Nat.Prime 60041 := prime_of_valid (c := cert_60041) (by decide)
theorem prime_60077 : Nat.Prime 60077 := prime_of_valid (c := cert_60077) (by decide)
theorem prime_60083 : Nat.Prime 60083 := prime_of_valid (c := cert_60083) (by decide)
theorem prime_60089 : Nat.Prime 60089 := prime_of_valid (c := cert_60089) (by decide)
theorem prime_60101 : Nat.Prime 60101 := prime_of_valid (c := cert_60101) (by decide)
theorem prime_60103 : Nat.Prime 60103 := prime_of_valid (c := cert_60103) (by decide)
theorem prime_60127 : Nat.Prime 60127 := prime_of_valid (c := cert_60127) (by decide)
theorem prime_60133 : Nat.Prime 60133 := prime_of_valid (c := cert_60133) (by decide)
theorem prime_60149 : Nat.Prime 60149 := prime_of_valid (c := cert_60149) (by decide)
theorem prime_60161 : Nat.Prime 60161 := prime_of_valid (c := cert_60161) (by decide)
theorem prime_60167 : Nat.Prime 60167 := prime_of_valid (c := cert_60167) (by decide)
theorem prime_60169 : Nat.Prime 60169 := prime_of_valid (c := cert_60169) (by decide)
theorem prime_60209 : Nat.Prime 60209 := prime_of_valid (c := cert_60209) (by decide)
theorem prime_60217 : Nat.Prime 60217 := prime_of_valid (c := cert_60217) (by decide)
theorem prime_60223 : Nat.Prime 60223 := prime_of_valid (c := cert_60223) (by decide)
theorem prime_60257 : Nat.Prime 60257 := prime_of_valid (c := cert_60257) (by decide)
theorem prime_60259 : Nat.Prime 60259 := prime_of_valid (c := cert_60259) (by decide)
theorem prime_60271 : Nat.Prime 60271 := prime_of_valid (c := cert_60271) (by decide)
theorem prime_60289 : Nat.Prime 60289 := prime_of_valid (c := cert_60289) (by decide)
theorem prime_60293 : Nat.Prime 60293 := prime_of_valid (c := cert_60293) (by decide)
theorem prime_60317 : Nat.Prime 60317 := prime_of_valid (c := cert_60317) (by decide)
theorem prime_60331 : Nat.Prime 60331 := prime_of_valid (c := cert_60331) (by decide)
theorem prime_60337 : Nat.Prime 60337 := prime_of_valid (c := cert_60337) (by decide)
theorem prime_60343 : Nat.Prime 60343 := prime_of_valid (c := cert_60343) (by decide)
theorem prime_60353 : Nat.Prime 60353 := prime_of_valid (c := cert_60353) (by decide)
theorem prime_60373 : Nat.Prime 60373 := prime_of_valid (c := cert_60373) (by decide)
theorem prime_60383 : Nat.Prime 60383 := prime_of_valid (c := cert_60383) (by decide)
theorem prime_60397 : Nat.Prime 60397 := prime_of_valid (c := cert_60397) (by decide)
theorem prime_60413 : Nat.Prime 60413 := prime_of_valid (c := cert_60413) (by decide)
theorem prime_60427 : Nat.Prime 60427 := prime_of_valid (c := cert_60427) (by decide)
theorem prime_60443 : Nat.Prime 60443 := prime_of_valid (c := cert_60443) (by decide)
theorem prime_60449 : Nat.Prime 60449 := prime_of_valid (c := cert_60449) (by decide)
theorem prime_60457 : Nat.Prime 60457 := prime_of_valid (c := cert_60457) (by decide)
theorem prime_60493 : Nat.Prime 60493 := prime_of_valid (c := cert_60493) (by decide)
theorem prime_60509 : Nat.Prime 60509 := prime_of_valid (c := cert_60509) (by decide)
theorem prime_60521 : Nat.Prime 60521 := prime_of_valid (c := cert_60521) (by decide)
theorem prime_60527 : Nat.Prime 60527 := prime_of_valid (c := cert_60527) (by decide)
theorem prime_60539 : Nat.Prime 60539 := prime_of_valid (c := cert_60539) (by decide)
theorem prime_60589 : Nat.Prime 60589 := prime_of_valid (c := cert_60589) (by decide)
theorem prime_60607 : Nat.Prime 60607 := prime_of_valid (c := cert_60607) (by decide)
theorem prime_60611 : Nat.Prime 60611 := prime_of_valid (c := cert_60611) (by decide)
theorem prime_60623 : Nat.Prime 60623 := prime_of_valid (c := cert_60623) (by decide)
theorem prime_60637 : Nat.Prime 60637 := prime_of_valid (c := cert_60637) (by decide)
theorem prime_60647 : Nat.Prime 60647 := prime_of_valid (c := cert_60647) (by decide)
theorem prime_60649 : Nat.Prime 60649 := prime_of_valid (c := cert_60649) (by decide)
theorem prime_60659 : Nat.Prime 60659 := prime_of_valid (c := cert_60659) (by decide)
theorem prime_60661 : Nat.Prime 60661 := prime_of_valid (c := cert_60661) (by decide)
theorem prime_60679 : Nat.Prime 60679 := prime_of_valid (c := cert_60679) (by decide)
theorem prime_60689 : Nat.Prime 60689 := prime_of_valid (c := cert_60689) (by decide)
theorem prime_60703 : Nat.Prime 60703 := prime_of_valid (c := cert_60703) (by decide)
theorem prime_60719 : Nat.Prime 60719 := prime_of_valid (c := cert_60719) (by decide)
theorem prime_60727 : Nat.Prime 60727 := prime_of_valid (c := cert_60727) (by decide)
theorem prime_60733 : Nat.Prime 60733 := prime_of_valid (c := cert_60733) (by decide)
theorem prime_60737 : Nat.Prime 60737 := prime_of_valid (c := cert_60737) (by decide)
theorem prime_60757 : Nat.Prime 60757 := prime_of_valid (c := cert_60757) (by decide)
theorem prime_60761 : Nat.Prime 60761 := prime_of_valid (c := cert_60761) (by decide)
theorem prime_60763 : Nat.Prime 60763 := prime_of_valid (c := cert_60763) (by decide)
theorem prime_60773 : Nat.Prime 60773 := prime_of_valid (c := cert_60773) (by decide)
theorem prime_60779 : Nat.Prime 60779 := prime_of_valid (c := cert_60779) (by decide)
theorem prime_60793 : Nat.Prime 60793 := prime_of_valid (c := cert_60793) (by decide)
theorem prime_60811 : Nat.Prime 60811 := prime_of_valid (c := cert_60811) (by decide)
theorem prime_60821 : Nat.Prime 60821 := prime_of_valid (c := cert_60821) (by decide)
theorem prime_60859 : Nat.Prime 60859 := prime_of_valid (c := cert_60859) (by decide)
theorem prime_60869 : Nat.Prime 60869 := prime_of_valid (c := cert_60869) (by decide)
theorem prime_60889 : Nat.Prime 60889 := prime_of_valid (c := cert_60889) (by decide)
theorem prime_60901 : Nat.Prime 60901 := prime_of_valid (c := cert_60901) (by decide)
theorem prime_60913 : Nat.Prime 60913 := prime_of_valid (c := cert_60913) (by decide)
theorem prime_60917 : Nat.Prime 60917 := prime_of_valid (c := cert_60917) (by decide)
theorem prime_60937 : Nat.Prime 60937 := prime_of_valid (c := cert_60937) (by decide)
theorem prime_60943 : Nat.Prime 60943 := prime_of_valid (c := cert_60943) (by decide)
theorem prime_60961 : Nat.Prime 60961 := prime_of_valid (c := cert_60961) (by decide)
theorem prime_61001 : Nat.Prime 61001 := prime_of_valid (c := cert_61001) (by decide)
theorem prime_61007 : Nat.Prime 61007 := prime_of_valid (c := cert_61007) (by decide)
theorem prime_61027 : Nat.Prime 61027 := prime_of_valid (c := cert_61027) (by decide)
theorem prime_61031 : Nat.Prime 61031 := prime_of_valid (c := cert_61031) (by decide)
theorem prime_61043 : Nat.Prime 61043 := prime_of_valid (c := cert_61043) (by decide)
theorem prime_61051 : Nat.Prime 61051 := prime_of_valid (c := cert_61051) (by decide)
theorem prime_61091 : Nat.Prime 61091 := prime_of_valid (c := cert_61091) (by decide)
theorem prime_61099 : Nat.Prime 61099 := prime_of_valid (c := cert_61099) (by decide)
theorem prime_61121 : Nat.Prime 61121 := prime_of_valid (c := cert_61121) (by decide)
theorem prime_61129 : Nat.Prime 61129 := prime_of_valid (c := cert_61129) (by decide)
theorem prime_61141 : Nat.Prime 61141 := prime_of_valid (c := cert_61141) (by decide)
theorem prime_61151 : Nat.Prime 61151 := prime_of_valid (c := cert_61151) (by decide)
theorem prime_61153 : Nat.Prime 61153 := prime_of_valid (c := cert_61153) (by decide)
theorem prime_61169 : Nat.Prime 61169 := prime_of_valid (c := cert_61169) (by decide)
theorem prime_61211 : Nat.Prime 61211 := prime_of_valid (c := cert_61211) (by decide)
theorem prime_61223 : Nat.Prime 61223 := prime_of_valid (c := cert_61223) (by decide)
theorem prime_61253 : Nat.Prime 61253 := prime_of_valid (c := cert_61253) (by decide)
theorem prime_61283 : Nat.Prime 61283 := prime_of_valid (c := cert_61283) (by decide)
theorem prime_61291 : Nat.Prime 61291 := prime_of_valid (c := cert_61291) (by decide)
theorem prime_61297 : Nat.Prime 61297 := prime_of_valid (c := cert_61297) (by decide)
theorem prime_61331 : Nat.Prime 61331 := prime_of_valid (c := cert_61331) (by decide)
theorem prime_61333 : Nat.Prime 61333 := prime_of_valid (c := cert_61333) (by decide)
theorem prime_61339 : Nat.Prime 61339 := prime_of_valid (c := cert_61339) (by decide)
theorem prime_61343 : Nat.Prime 61343 := prime_of_valid (c := cert_61343) (by decide)
theorem prime_61357 : Nat.Prime 61357 := prime_of_valid (c := cert_61357) (by decide)
theorem prime_61363 : Nat.Prime 61363 := prime_of_valid (c := cert_61363) (by decide)
theorem prime_61379 : Nat.Prime 61379 := prime_of_valid (c := cert_61379) (by decide)
theorem prime_61381 : Nat.Prime 61381 := prime_of_valid (c := cert_61381) (by decide)
theorem prime_61403 : Nat.Prime 61403 := prime_of_valid (c := cert_61403) (by decide)
theorem prime_61409 : Nat.Prime 61409 := prime_of_valid (c := cert_61409) (by decide)
theorem prime_61417 : Nat.Prime 61417 := prime_of_valid (c := cert_61417) (by decide)
theorem prime_61441 : Nat.Prime 61441 := prime_of_valid (c := cert_61441) (by decide)
theorem prime_61463 : Nat.Prime 61463 := prime_of_valid (c := cert_61463) (by decide)
theorem prime_61469 : Nat.Prime 61469 := prime_of_valid (c := cert_61469) (by decide)
theorem prime_61471 : Nat.Prime 61471 := prime_of_valid (c := cert_61471) (by decide)
theorem prime_61483 : Nat.Prime 61483 := prime_of_valid (c := cert_61483) (by decide)
theorem prime_61487 : Nat.Prime 61487 := prime_of_valid (c := cert_61487) (by decide)
theorem prime_61493 : Nat.Prime 61493 := prime_of_valid (c := cert_61493) (by decide)
theorem prime_61507 : Nat.Prime 61507 := prime_of_valid (c := cert_61507) (by decide)
theorem prime_61511 : Nat.Prime 61511 := prime_of_valid (c := cert_61511) (by decide)
theorem prime_61519 : Nat.Prime 61519 := prime_of_valid (c := cert_61519) (by decide)
theorem prime_61543 : Nat.Prime 61543 := prime_of_valid (c := cert_61543) (by decide)
theorem prime_61547 : Nat.Prime 61547 := prime_of_valid (c := cert_61547) (by decide)
theorem prime_61553 : Nat.Prime 61553 := prime_of_valid (c := cert_61553) (by decide)
theorem prime_61561 : Nat.Prime 61561 := prime_of_valid (c := cert_61561) (by decide)
theorem prime_61583 : Nat.Prime 61583 := prime_of_valid (c := cert_61583) (by decide)
theorem prime_61603 : Nat.Prime 61603 := prime_of_valid (c := cert_61603) (by decide)
theorem prime_61609 : Nat.Prime 61609 := prime_of_valid (c := cert_61609) (by decide)
theorem prime_61613 : Nat.Prime 61613 := prime_of_valid (c := cert_61613) (by decide)
theorem prime_61627 : Nat.Prime 61627 := prime_of_valid (c := cert_61627) (by decide)
theorem prime_61631 : Nat.Prime 61631 := prime_of_valid (c := cert_61631) (by decide)
theorem prime_61637 : Nat.Prime 61637 := prime_of_valid (c := cert_61637) (by decide)
theorem prime_61643 : Nat.Prime 61643 := prime_of_valid (c := cert_61643) (by decide)
theorem prime_61651 : Nat.Prime 61651 := prime_of_valid (c := cert_61651) (by decide)
theorem prime_61667 : Nat.Prime 61667 := prime_of_valid (c := cert_61667) (by decide)
theorem prime_61681 : Nat.Prime 61681 := prime_of_valid (c := cert_61681) (by decide)
theorem prime_61687 : Nat.Prime 61687 := prime_of_valid (c := cert_61687) (by decide)
theorem prime_61703 : Nat.Prime 61703 := prime_of_valid (c := cert_61703) (by decide)
theorem prime_61717 : Nat.Prime 61717 := prime_of_valid (c := cert_61717) (by decide)
theorem prime_61723 : Nat.Prime 61723 := prime_of_valid (c := cert_61723) (by decide)
theorem prime_61751 : Nat.Prime 61751 := prime_of_valid (c := cert_61751) (by decide)
theorem prime_61757 : Nat.Prime 61757 := prime_of_valid (c := cert_61757) (by decide)
theorem prime_61781 : Nat.Prime 61781 := prime_of_valid (c := cert_61781) (by decide)
theorem prime_61813 : Nat.Prime 61813 := prime_of_valid (c := cert_61813) (by decide)
theorem prime_61837 : Nat.Prime 61837 := prime_of_valid (c := cert_61837) (by decide)
theorem prime_61843 : Nat.Prime 61843 := prime_of_valid (c := cert_61843) (by decide)
theorem prime_61861 : Nat.Prime 61861 := prime_of_valid (c := cert_61861) (by decide)
theorem prime_61879 : Nat.Prime 61879 := prime_of_valid (c := cert_61879) (by decide)
theorem prime_61909 : Nat.Prime 61909 := prime_of_valid (c := cert_61909) (by decide)
theorem prime_61927 : Nat.Prime 61927 := prime_of_valid (c := cert_61927) (by decide)
theorem prime_61933 : Nat.Prime 61933 := prime_of_valid (c := cert_61933) (by decide)
theorem prime_61961 : Nat.Prime 61961 := prime_of_valid (c := cert_61961) (by decide)
theorem prime_61967 : Nat.Prime 61967 := prime_of_valid (c := cert_61967) (by decide)
theorem prime_61979 : Nat.Prime 61979 := prime_of_valid (c := cert_61979) (by decide)
theorem prime_61981 : Nat.Prime 61981 := prime_of_valid (c := cert_61981) (by decide)
theorem prime_61987 : Nat.Prime 61987 := prime_of_valid (c := cert_61987) (by decide)
theorem prime_61991 : Nat.Prime 61991 := prime_of_valid (c := cert_61991) (by decide)
theorem prime_62003 : Nat.Prime 62003 := prime_of_valid (c := cert_62003) (by decide)
theorem prime_62011 : Nat.Prime 62011 := prime_of_valid (c := cert_62011) (by decide)
theorem prime_62017 : Nat.Prime 62017 := prime_of_valid (c := cert_62017) (by decide)
theorem prime_62039 : Nat.Prime 62039 := prime_of_valid (c := cert_62039) (by decide)
theorem prime_62047 : Nat.Prime 62047 := prime_of_valid (c := cert_62047) (by decide)
theorem prime_62053 : Nat.Prime 62053 := prime_of_valid (c := cert_62053) (by decide)
theorem prime_62057 : Nat.Prime 62057 := prime_of_valid (c := cert_62057) (by decide)
theorem prime_62071 : Nat.Prime 62071 := prime_of_valid (c := cert_62071) (by decide)
theorem prime_62081 : Nat.Prime 62081 := prime_of_valid (c := cert_62081) (by decide)
theorem prime_62099 : Nat.Prime 62099 := prime_of_valid (c := cert_62099) (by decide)
theorem prime_62119 : Nat.Prime 62119 := prime_of_valid (c := cert_62119) (by decide)
theorem prime_62129 : Nat.Prime 62129 := prime_of_valid (c := cert_62129) (by decide)
theorem prime_62131 : Nat.Prime 62131 := prime_of_valid (c := cert_62131) (by decide)
theorem prime_62137 : Nat.Prime 62137 := prime_of_valid (c := cert_62137) (by decide)
theorem prime_62141 : Nat.Prime 62141 := prime_of_valid (c := cert_62141) (by decide)
theorem prime_62143 : Nat.Prime 62143 := prime_of_valid (c := cert_62143) (by decide)
theorem prime_62171 : Nat.Prime 62171 := prime_of_valid (c := cert_62171) (by decide)
theorem prime_62189 : Nat.Prime 62189 := prime_of_valid (c := cert_62189) (by decide)
theorem prime_62191 : Nat.Prime 62191 := prime_of_valid (c := cert_62191) (by decide)
theorem prime_62201 : Nat.Prime 62201 := prime_of_valid (c := cert_62201) (by decide)
theorem prime_62207 : Nat.Prime 62207 := prime_of_valid (c := cert_62207) (by decide)
theorem prime_62213 : Nat.Prime 62213 := prime_of_valid (c := cert_62213) (by decide)
theorem prime_62219 : Nat.Prime 62219 := prime_of_valid (c := cert_62219) (by decide)
theorem prime_62233 : Nat.Prime 62233 := prime_of_valid (c := cert_62233) (by decide)
theorem prime_62273 : Nat.Prime 62273 := prime_of_valid (c := cert_62273) (by decide)
theorem prime_62297 : Nat.Prime 62297 := prime_of_valid (c := cert_62297) (by decide)
theorem prime_62299 : Nat.Prime 62299 := prime_of_valid (c := cert_62299) (by decide)
theorem prime_62303 : Nat.Prime 62303 := prime_of_valid (c := cert_62303) (by decide)
theorem prime_62311 : Nat.Prime 62311 := prime_of_valid (c := cert_62311) (by decide)
theorem prime_62323 : Nat.Prime 62323 := prime_of_valid (c := cert_62323) (by decide)
theorem prime_62327 : Nat.Prime 62327 := prime_of_valid (c := cert_62327) (by decide)
theorem prime_62347 : Nat.Prime 62347 := prime_of_valid (c := cert_62347) (by decide)
theorem prime_62383 : Nat.Prime 62383 := prime_of_valid (c := cert_62383) (by decide)
theorem prime_62401 : Nat.Prime 62401 := prime_of_valid (c := cert_62401) (by decide)
theorem prime_62423 : Nat.Prime 62423 := prime_of_valid (c := cert_62423) (by decide)
theorem prime_62459 : Nat.Prime 62459 := prime_of_valid (c := cert_62459) (by decide)

#print axioms Elkies28.PrattData.prime_62459

end Elkies28.PrattData
