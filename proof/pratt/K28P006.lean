import PrattCompact
import pratt.K28P000
import pratt.K28P001
import pratt.K28P002
import pratt.K28P003

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.PrattData
open Elkies28.PrattCompact

def cert_62467 : Cert := ⟨62467, 3, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (359, 1, cert_359)]⟩
def cert_62473 : Cert := ⟨62473, 5, [(2, 3, cert_2), (3, 1, cert_3), (19, 1, cert_19), (137, 1, cert_137)]⟩
def cert_62477 : Cert := ⟨62477, 2, [(2, 2, cert_2), (15619, 1, cert_15619)]⟩
def cert_62483 : Cert := ⟨62483, 2, [(2, 1, cert_2), (7, 1, cert_7), (4463, 1, cert_4463)]⟩
def cert_62497 : Cert := ⟨62497, 10, [(2, 5, cert_2), (3, 2, cert_3), (7, 1, cert_7), (31, 1, cert_31)]⟩
def cert_62501 : Cert := ⟨62501, 2, [(2, 2, cert_2), (5, 6, cert_5)]⟩
def cert_62507 : Cert := ⟨62507, 2, [(2, 1, cert_2), (31253, 1, cert_31253)]⟩
def cert_62533 : Cert := ⟨62533, 2, [(2, 2, cert_2), (3, 4, cert_3), (193, 1, cert_193)]⟩
def cert_62539 : Cert := ⟨62539, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1489, 1, cert_1489)]⟩
def cert_62549 : Cert := ⟨62549, 2, [(2, 2, cert_2), (19, 1, cert_19), (823, 1, cert_823)]⟩
def cert_62563 : Cert := ⟨62563, 3, [(2, 1, cert_2), (3, 1, cert_3), (10427, 1, cert_10427)]⟩
def cert_62581 : Cert := ⟨62581, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (149, 1, cert_149)]⟩
def cert_62591 : Cert := ⟨62591, 7, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (569, 1, cert_569)]⟩
def cert_62597 : Cert := ⟨62597, 2, [(2, 2, cert_2), (15649, 1, cert_15649)]⟩
def cert_62603 : Cert := ⟨62603, 2, [(2, 1, cert_2), (113, 1, cert_113), (277, 1, cert_277)]⟩
def cert_62617 : Cert := ⟨62617, 5, [(2, 3, cert_2), (3, 1, cert_3), (2609, 1, cert_2609)]⟩
def cert_62627 : Cert := ⟨62627, 2, [(2, 1, cert_2), (173, 1, cert_173), (181, 1, cert_181)]⟩
def cert_62633 : Cert := ⟨62633, 3, [(2, 3, cert_2), (7829, 1, cert_7829)]⟩
def cert_62639 : Cert := ⟨62639, 11, [(2, 1, cert_2), (31319, 1, cert_31319)]⟩
def cert_62653 : Cert := ⟨62653, 2, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (227, 1, cert_227)]⟩
def cert_62659 : Cert := ⟨62659, 3, [(2, 1, cert_2), (3, 2, cert_3), (59, 2, cert_59)]⟩
def cert_62683 : Cert := ⟨62683, 3, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (337, 1, cert_337)]⟩
def cert_62701 : Cert := ⟨62701, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (11, 1, cert_11), (19, 1, cert_19)]⟩
def cert_62723 : Cert := ⟨62723, 2, [(2, 1, cert_2), (11, 1, cert_11), (2851, 1, cert_2851)]⟩
def cert_62743 : Cert := ⟨62743, 7, [(2, 1, cert_2), (3, 1, cert_3), (10457, 1, cert_10457)]⟩
def cert_62753 : Cert := ⟨62753, 3, [(2, 5, cert_2), (37, 1, cert_37), (53, 1, cert_53)]⟩
def cert_62761 : Cert := ⟨62761, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (523, 1, cert_523)]⟩
def cert_62773 : Cert := ⟨62773, 5, [(2, 2, cert_2), (3, 1, cert_3), (5231, 1, cert_5231)]⟩
def cert_62791 : Cert := ⟨62791, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13), (23, 1, cert_23)]⟩
def cert_62801 : Cert := ⟨62801, 3, [(2, 4, cert_2), (5, 2, cert_5), (157, 1, cert_157)]⟩
def cert_62819 : Cert := ⟨62819, 2, [(2, 1, cert_2), (7, 2, cert_7), (641, 1, cert_641)]⟩
def cert_62827 : Cert := ⟨62827, 3, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (283, 1, cert_283)]⟩
def cert_62851 : Cert := ⟨62851, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (419, 1, cert_419)]⟩
def cert_62861 : Cert := ⟨62861, 3, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (449, 1, cert_449)]⟩
def cert_62869 : Cert := ⟨62869, 2, [(2, 2, cert_2), (3, 1, cert_3), (13, 2, cert_13), (31, 1, cert_31)]⟩
def cert_62873 : Cert := ⟨62873, 3, [(2, 3, cert_2), (29, 1, cert_29), (271, 1, cert_271)]⟩
def cert_62897 : Cert := ⟨62897, 3, [(2, 4, cert_2), (3931, 1, cert_3931)]⟩
def cert_62903 : Cert := ⟨62903, 5, [(2, 1, cert_2), (7, 1, cert_7), (4493, 1, cert_4493)]⟩
def cert_62921 : Cert := ⟨62921, 14, [(2, 3, cert_2), (5, 1, cert_5), (11, 2, cert_11), (13, 1, cert_13)]⟩
def cert_62927 : Cert := ⟨62927, 5, [(2, 1, cert_2), (73, 1, cert_73), (431, 1, cert_431)]⟩
def cert_62929 : Cert := ⟨62929, 14, [(2, 4, cert_2), (3, 2, cert_3), (19, 1, cert_19), (23, 1, cert_23)]⟩
def cert_62939 : Cert := ⟨62939, 2, [(2, 1, cert_2), (31469, 1, cert_31469)]⟩
def cert_62969 : Cert := ⟨62969, 3, [(2, 3, cert_2), (17, 1, cert_17), (463, 1, cert_463)]⟩
def cert_62971 : Cert := ⟨62971, 10, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2099, 1, cert_2099)]⟩
def cert_62981 : Cert := ⟨62981, 2, [(2, 2, cert_2), (5, 1, cert_5), (47, 1, cert_47), (67, 1, cert_67)]⟩
def cert_62987 : Cert := ⟨62987, 2, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (409, 1, cert_409)]⟩
def cert_62989 : Cert := ⟨62989, 2, [(2, 2, cert_2), (3, 1, cert_3), (29, 1, cert_29), (181, 1, cert_181)]⟩
def cert_63029 : Cert := ⟨63029, 2, [(2, 2, cert_2), (7, 1, cert_7), (2251, 1, cert_2251)]⟩
def cert_63031 : Cert := ⟨63031, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (191, 1, cert_191)]⟩
def cert_63059 : Cert := ⟨63059, 2, [(2, 1, cert_2), (41, 1, cert_41), (769, 1, cert_769)]⟩
def cert_63067 : Cert := ⟨63067, 2, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (457, 1, cert_457)]⟩
def cert_63073 : Cert := ⟨63073, 5, [(2, 5, cert_2), (3, 3, cert_3), (73, 1, cert_73)]⟩
def cert_63079 : Cert := ⟨63079, 3, [(2, 1, cert_2), (3, 1, cert_3), (10513, 1, cert_10513)]⟩
def cert_63097 : Cert := ⟨63097, 5, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (239, 1, cert_239)]⟩
def cert_63103 : Cert := ⟨63103, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (809, 1, cert_809)]⟩
def cert_63113 : Cert := ⟨63113, 3, [(2, 3, cert_2), (7, 3, cert_7), (23, 1, cert_23)]⟩
def cert_63127 : Cert := ⟨63127, 3, [(2, 1, cert_2), (3, 3, cert_3), (7, 1, cert_7), (167, 1, cert_167)]⟩
def cert_63149 : Cert := ⟨63149, 2, [(2, 2, cert_2), (15787, 1, cert_15787)]⟩
def cert_63179 : Cert := ⟨63179, 2, [(2, 1, cert_2), (31, 1, cert_31), (1019, 1, cert_1019)]⟩
def cert_63197 : Cert := ⟨63197, 2, [(2, 2, cert_2), (7, 1, cert_7), (37, 1, cert_37), (61, 1, cert_61)]⟩
def cert_63199 : Cert := ⟨63199, 3, [(2, 1, cert_2), (3, 2, cert_3), (3511, 1, cert_3511)]⟩
def cert_63211 : Cert := ⟨63211, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 2, cert_7), (43, 1, cert_43)]⟩
def cert_63241 : Cert := ⟨63241, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (31, 1, cert_31)]⟩
def cert_63247 : Cert := ⟨63247, 5, [(2, 1, cert_2), (3, 1, cert_3), (83, 1, cert_83), (127, 1, cert_127)]⟩
def cert_63277 : Cert := ⟨63277, 2, [(2, 2, cert_2), (3, 1, cert_3), (5273, 1, cert_5273)]⟩
def cert_63281 : Cert := ⟨63281, 6, [(2, 4, cert_2), (5, 1, cert_5), (7, 1, cert_7), (113, 1, cert_113)]⟩
def cert_63299 : Cert := ⟨63299, 2, [(2, 1, cert_2), (31649, 1, cert_31649)]⟩
def cert_63311 : Cert := ⟨63311, 17, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (487, 1, cert_487)]⟩
def cert_63313 : Cert := ⟨63313, 5, [(2, 4, cert_2), (3, 1, cert_3), (1319, 1, cert_1319)]⟩
def cert_63317 : Cert := ⟨63317, 2, [(2, 2, cert_2), (11, 1, cert_11), (1439, 1, cert_1439)]⟩
def cert_63331 : Cert := ⟨63331, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2111, 1, cert_2111)]⟩
def cert_63337 : Cert := ⟨63337, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (29, 1, cert_29)]⟩
def cert_63361 : Cert := ⟨63361, 37, [(2, 7, cert_2), (3, 2, cert_3), (5, 1, cert_5), (11, 1, cert_11)]⟩
def cert_63367 : Cert := ⟨63367, 3, [(2, 1, cert_2), (3, 1, cert_3), (59, 1, cert_59), (179, 1, cert_179)]⟩
def cert_63377 : Cert := ⟨63377, 3, [(2, 4, cert_2), (17, 1, cert_17), (233, 1, cert_233)]⟩
def cert_63389 : Cert := ⟨63389, 2, [(2, 2, cert_2), (13, 1, cert_13), (23, 1, cert_23), (53, 1, cert_53)]⟩
def cert_63391 : Cert := ⟨63391, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2113, 1, cert_2113)]⟩
def cert_63409 : Cert := ⟨63409, 7, [(2, 4, cert_2), (3, 1, cert_3), (1321, 1, cert_1321)]⟩
def cert_63419 : Cert := ⟨63419, 2, [(2, 1, cert_2), (37, 1, cert_37), (857, 1, cert_857)]⟩
def cert_63421 : Cert := ⟨63421, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (151, 1, cert_151)]⟩
def cert_63439 : Cert := ⟨63439, 3, [(2, 1, cert_2), (3, 1, cert_3), (97, 1, cert_97), (109, 1, cert_109)]⟩
def cert_63443 : Cert := ⟨63443, 2, [(2, 1, cert_2), (31721, 1, cert_31721)]⟩
def cert_63463 : Cert := ⟨63463, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1511, 1, cert_1511)]⟩
def cert_63467 : Cert := ⟨63467, 2, [(2, 1, cert_2), (13, 1, cert_13), (2441, 1, cert_2441)]⟩
def cert_63473 : Cert := ⟨63473, 3, [(2, 4, cert_2), (3967, 1, cert_3967)]⟩
def cert_63487 : Cert := ⟨63487, 3, [(2, 1, cert_2), (3, 2, cert_3), (3527, 1, cert_3527)]⟩
def cert_63499 : Cert := ⟨63499, 3, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (557, 1, cert_557)]⟩
def cert_63521 : Cert := ⟨63521, 3, [(2, 5, cert_2), (5, 1, cert_5), (397, 1, cert_397)]⟩
def cert_63527 : Cert := ⟨63527, 5, [(2, 1, cert_2), (23, 1, cert_23), (1381, 1, cert_1381)]⟩
def cert_63533 : Cert := ⟨63533, 3, [(2, 2, cert_2), (7, 1, cert_7), (2269, 1, cert_2269)]⟩
def cert_63541 : Cert := ⟨63541, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (353, 1, cert_353)]⟩
def cert_63559 : Cert := ⟨63559, 3, [(2, 1, cert_2), (3, 3, cert_3), (11, 1, cert_11), (107, 1, cert_107)]⟩
def cert_63577 : Cert := ⟨63577, 5, [(2, 3, cert_2), (3, 2, cert_3), (883, 1, cert_883)]⟩
def cert_63587 : Cert := ⟨63587, 2, [(2, 1, cert_2), (31793, 1, cert_31793)]⟩
def cert_63589 : Cert := ⟨63589, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (757, 1, cert_757)]⟩
def cert_63599 : Cert := ⟨63599, 7, [(2, 1, cert_2), (31799, 1, cert_31799)]⟩
def cert_63601 : Cert := ⟨63601, 7, [(2, 4, cert_2), (3, 1, cert_3), (5, 2, cert_5), (53, 1, cert_53)]⟩
def cert_63607 : Cert := ⟨63607, 3, [(2, 1, cert_2), (3, 1, cert_3), (10601, 1, cert_10601)]⟩
def cert_63611 : Cert := ⟨63611, 2, [(2, 1, cert_2), (5, 1, cert_5), (6361, 1, cert_6361)]⟩
def cert_63617 : Cert := ⟨63617, 3, [(2, 7, cert_2), (7, 1, cert_7), (71, 1, cert_71)]⟩
def cert_63629 : Cert := ⟨63629, 2, [(2, 2, cert_2), (15907, 1, cert_15907)]⟩
def cert_63647 : Cert := ⟨63647, 5, [(2, 1, cert_2), (11, 2, cert_11), (263, 1, cert_263)]⟩
def cert_63649 : Cert := ⟨63649, 7, [(2, 5, cert_2), (3, 2, cert_3), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_63671 : Cert := ⟨63671, 11, [(2, 1, cert_2), (5, 1, cert_5), (6367, 1, cert_6367)]⟩
def cert_63689 : Cert := ⟨63689, 3, [(2, 3, cert_2), (19, 1, cert_19), (419, 1, cert_419)]⟩
def cert_63691 : Cert := ⟨63691, 15, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (193, 1, cert_193)]⟩
def cert_63703 : Cert := ⟨63703, 3, [(2, 1, cert_2), (3, 2, cert_3), (3539, 1, cert_3539)]⟩
def cert_63709 : Cert := ⟨63709, 6, [(2, 2, cert_2), (3, 1, cert_3), (5309, 1, cert_5309)]⟩
def cert_63719 : Cert := ⟨63719, 13, [(2, 1, cert_2), (31859, 1, cert_31859)]⟩
def cert_63727 : Cert := ⟨63727, 6, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (19, 1, cert_19), (43, 1, cert_43)]⟩
def cert_63737 : Cert := ⟨63737, 3, [(2, 3, cert_2), (31, 1, cert_31), (257, 1, cert_257)]⟩
def cert_63743 : Cert := ⟨63743, 5, [(2, 1, cert_2), (7, 1, cert_7), (29, 1, cert_29), (157, 1, cert_157)]⟩
def cert_63761 : Cert := ⟨63761, 3, [(2, 4, cert_2), (5, 1, cert_5), (797, 1, cert_797)]⟩
def cert_63773 : Cert := ⟨63773, 2, [(2, 2, cert_2), (107, 1, cert_107), (149, 1, cert_149)]⟩
def cert_63781 : Cert := ⟨63781, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1063, 1, cert_1063)]⟩
def cert_63793 : Cert := ⟨63793, 5, [(2, 4, cert_2), (3, 2, cert_3), (443, 1, cert_443)]⟩
def cert_63799 : Cert := ⟨63799, 6, [(2, 1, cert_2), (3, 1, cert_3), (7, 3, cert_7), (31, 1, cert_31)]⟩
def cert_63803 : Cert := ⟨63803, 2, [(2, 1, cert_2), (19, 1, cert_19), (23, 1, cert_23), (73, 1, cert_73)]⟩
def cert_63823 : Cert := ⟨63823, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (967, 1, cert_967)]⟩
def cert_63839 : Cert := ⟨63839, 29, [(2, 1, cert_2), (59, 1, cert_59), (541, 1, cert_541)]⟩
def cert_63841 : Cert := ⟨63841, 17, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (19, 1, cert_19)]⟩
def cert_63853 : Cert := ⟨63853, 2, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (313, 1, cert_313)]⟩
def cert_63857 : Cert := ⟨63857, 3, [(2, 4, cert_2), (13, 1, cert_13), (307, 1, cert_307)]⟩
def cert_63863 : Cert := ⟨63863, 5, [(2, 1, cert_2), (37, 1, cert_37), (863, 1, cert_863)]⟩
def cert_63901 : Cert := ⟨63901, 7, [(2, 2, cert_2), (3, 2, cert_3), (5, 2, cert_5), (71, 1, cert_71)]⟩
def cert_63907 : Cert := ⟨63907, 2, [(2, 1, cert_2), (3, 1, cert_3), (10651, 1, cert_10651)]⟩
def cert_63913 : Cert := ⟨63913, 13, [(2, 3, cert_2), (3, 1, cert_3), (2663, 1, cert_2663)]⟩
def cert_63929 : Cert := ⟨63929, 3, [(2, 3, cert_2), (61, 1, cert_61), (131, 1, cert_131)]⟩
def cert_63949 : Cert := ⟨63949, 2, [(2, 2, cert_2), (3, 1, cert_3), (73, 2, cert_73)]⟩
def cert_63977 : Cert := ⟨63977, 3, [(2, 3, cert_2), (11, 1, cert_11), (727, 1, cert_727)]⟩
def cert_63997 : Cert := ⟨63997, 2, [(2, 2, cert_2), (3, 1, cert_3), (5333, 1, cert_5333)]⟩
def cert_64007 : Cert := ⟨64007, 5, [(2, 1, cert_2), (32003, 1, cert_32003)]⟩
def cert_64013 : Cert := ⟨64013, 2, [(2, 2, cert_2), (13, 1, cert_13), (1231, 1, cert_1231)]⟩
def cert_64019 : Cert := ⟨64019, 2, [(2, 1, cert_2), (32009, 1, cert_32009)]⟩
def cert_64033 : Cert := ⟨64033, 5, [(2, 5, cert_2), (3, 1, cert_3), (23, 1, cert_23), (29, 1, cert_29)]⟩
def cert_64037 : Cert := ⟨64037, 2, [(2, 2, cert_2), (7, 1, cert_7), (2287, 1, cert_2287)]⟩
def cert_64063 : Cert := ⟨64063, 3, [(2, 1, cert_2), (3, 2, cert_3), (3559, 1, cert_3559)]⟩
def cert_64067 : Cert := ⟨64067, 5, [(2, 1, cert_2), (103, 1, cert_103), (311, 1, cert_311)]⟩
def cert_64081 : Cert := ⟨64081, 11, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (89, 1, cert_89)]⟩
def cert_64091 : Cert := ⟨64091, 2, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (17, 1, cert_17), (29, 1, cert_29)]⟩
def cert_64109 : Cert := ⟨64109, 2, [(2, 2, cert_2), (11, 1, cert_11), (31, 1, cert_31), (47, 1, cert_47)]⟩
def cert_64123 : Cert := ⟨64123, 2, [(2, 1, cert_2), (3, 1, cert_3), (10687, 1, cert_10687)]⟩
def cert_64151 : Cert := ⟨64151, 17, [(2, 1, cert_2), (5, 2, cert_5), (1283, 1, cert_1283)]⟩
def cert_64153 : Cert := ⟨64153, 5, [(2, 3, cert_2), (3, 6, cert_3), (11, 1, cert_11)]⟩
def cert_64157 : Cert := ⟨64157, 2, [(2, 2, cert_2), (43, 1, cert_43), (373, 1, cert_373)]⟩
def cert_64171 : Cert := ⟨64171, 7, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (23, 1, cert_23), (31, 1, cert_31)]⟩
def cert_64189 : Cert := ⟨64189, 2, [(2, 2, cert_2), (3, 2, cert_3), (1783, 1, cert_1783)]⟩
def cert_64217 : Cert := ⟨64217, 3, [(2, 3, cert_2), (23, 1, cert_23), (349, 1, cert_349)]⟩
def cert_64223 : Cert := ⟨64223, 5, [(2, 1, cert_2), (163, 1, cert_163), (197, 1, cert_197)]⟩
def cert_64271 : Cert := ⟨64271, 7, [(2, 1, cert_2), (5, 1, cert_5), (6427, 1, cert_6427)]⟩
def cert_64279 : Cert := ⟨64279, 29, [(2, 1, cert_2), (3, 2, cert_3), (3571, 1, cert_3571)]⟩
def cert_64301 : Cert := ⟨64301, 2, [(2, 2, cert_2), (5, 2, cert_5), (643, 1, cert_643)]⟩
def cert_64303 : Cert := ⟨64303, 6, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1531, 1, cert_1531)]⟩
def cert_64319 : Cert := ⟨64319, 13, [(2, 1, cert_2), (32159, 1, cert_32159)]⟩
def cert_64327 : Cert := ⟨64327, 3, [(2, 1, cert_2), (3, 1, cert_3), (71, 1, cert_71), (151, 1, cert_151)]⟩
def cert_64333 : Cert := ⟨64333, 2, [(2, 2, cert_2), (3, 2, cert_3), (1787, 1, cert_1787)]⟩
def cert_64373 : Cert := ⟨64373, 2, [(2, 2, cert_2), (7, 1, cert_7), (11, 2, cert_11), (19, 1, cert_19)]⟩
def cert_64381 : Cert := ⟨64381, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (29, 1, cert_29), (37, 1, cert_37)]⟩
def cert_64399 : Cert := ⟨64399, 3, [(2, 1, cert_2), (3, 1, cert_3), (10733, 1, cert_10733)]⟩
def cert_64403 : Cert := ⟨64403, 5, [(2, 1, cert_2), (13, 1, cert_13), (2477, 1, cert_2477)]⟩
def cert_64433 : Cert := ⟨64433, 3, [(2, 4, cert_2), (4027, 1, cert_4027)]⟩
def cert_64439 : Cert := ⟨64439, 7, [(2, 1, cert_2), (11, 1, cert_11), (29, 1, cert_29), (101, 1, cert_101)]⟩
def cert_64451 : Cert := ⟨64451, 2, [(2, 1, cert_2), (5, 2, cert_5), (1289, 1, cert_1289)]⟩
def cert_64453 : Cert := ⟨64453, 2, [(2, 2, cert_2), (3, 1, cert_3), (41, 1, cert_41), (131, 1, cert_131)]⟩
def cert_64483 : Cert := ⟨64483, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (977, 1, cert_977)]⟩
def cert_64489 : Cert := ⟨64489, 7, [(2, 3, cert_2), (3, 1, cert_3), (2687, 1, cert_2687)]⟩
def cert_64499 : Cert := ⟨64499, 2, [(2, 1, cert_2), (7, 1, cert_7), (17, 1, cert_17), (271, 1, cert_271)]⟩
def cert_64513 : Cert := ⟨64513, 5, [(2, 10, cert_2), (3, 2, cert_3), (7, 1, cert_7)]⟩
def cert_64553 : Cert := ⟨64553, 3, [(2, 3, cert_2), (8069, 1, cert_8069)]⟩
def cert_64577 : Cert := ⟨64577, 3, [(2, 6, cert_2), (1009, 1, cert_1009)]⟩
def cert_64579 : Cert := ⟨64579, 2, [(2, 1, cert_2), (3, 1, cert_3), (47, 1, cert_47), (229, 1, cert_229)]⟩
def cert_64591 : Cert := ⟨64591, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2153, 1, cert_2153)]⟩
def cert_64601 : Cert := ⟨64601, 3, [(2, 3, cert_2), (5, 2, cert_5), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_64609 : Cert := ⟨64609, 35, [(2, 5, cert_2), (3, 1, cert_3), (673, 1, cert_673)]⟩
def cert_64613 : Cert := ⟨64613, 2, [(2, 2, cert_2), (29, 1, cert_29), (557, 1, cert_557)]⟩
def cert_64621 : Cert := ⟨64621, 6, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (359, 1, cert_359)]⟩
def cert_64627 : Cert := ⟨64627, 5, [(2, 1, cert_2), (3, 1, cert_3), (10771, 1, cert_10771)]⟩
def cert_64633 : Cert := ⟨64633, 5, [(2, 3, cert_2), (3, 1, cert_3), (2693, 1, cert_2693)]⟩
def cert_64661 : Cert := ⟨64661, 2, [(2, 2, cert_2), (5, 1, cert_5), (53, 1, cert_53), (61, 1, cert_61)]⟩
def cert_64663 : Cert := ⟨64663, 6, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (829, 1, cert_829)]⟩
def cert_64667 : Cert := ⟨64667, 2, [(2, 1, cert_2), (7, 1, cert_7), (31, 1, cert_31), (149, 1, cert_149)]⟩
def cert_64679 : Cert := ⟨64679, 17, [(2, 1, cert_2), (73, 1, cert_73), (443, 1, cert_443)]⟩
def cert_64693 : Cert := ⟨64693, 2, [(2, 2, cert_2), (3, 3, cert_3), (599, 1, cert_599)]⟩
def cert_64709 : Cert := ⟨64709, 3, [(2, 2, cert_2), (7, 1, cert_7), (2311, 1, cert_2311)]⟩
def cert_64717 : Cert := ⟨64717, 2, [(2, 2, cert_2), (3, 1, cert_3), (5393, 1, cert_5393)]⟩
def cert_64747 : Cert := ⟨64747, 5, [(2, 1, cert_2), (3, 3, cert_3), (11, 1, cert_11), (109, 1, cert_109)]⟩
def cert_64763 : Cert := ⟨64763, 2, [(2, 1, cert_2), (32381, 1, cert_32381)]⟩
def cert_64781 : Cert := ⟨64781, 2, [(2, 2, cert_2), (5, 1, cert_5), (41, 1, cert_41), (79, 1, cert_79)]⟩
def cert_64783 : Cert := ⟨64783, 5, [(2, 1, cert_2), (3, 2, cert_3), (59, 1, cert_59), (61, 1, cert_61)]⟩
def cert_64793 : Cert := ⟨64793, 3, [(2, 3, cert_2), (7, 1, cert_7), (13, 1, cert_13), (89, 1, cert_89)]⟩
def cert_64817 : Cert := ⟨64817, 3, [(2, 4, cert_2), (4051, 1, cert_4051)]⟩
def cert_64849 : Cert := ⟨64849, 13, [(2, 4, cert_2), (3, 1, cert_3), (7, 1, cert_7), (193, 1, cert_193)]⟩
def cert_64853 : Cert := ⟨64853, 2, [(2, 2, cert_2), (31, 1, cert_31), (523, 1, cert_523)]⟩
def cert_64871 : Cert := ⟨64871, 7, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (499, 1, cert_499)]⟩
def cert_64877 : Cert := ⟨64877, 3, [(2, 2, cert_2), (7, 2, cert_7), (331, 1, cert_331)]⟩
def cert_64879 : Cert := ⟨64879, 6, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (983, 1, cert_983)]⟩
def cert_64891 : Cert := ⟨64891, 10, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (103, 1, cert_103)]⟩
def cert_64919 : Cert := ⟨64919, 7, [(2, 1, cert_2), (7, 1, cert_7), (4637, 1, cert_4637)]⟩
def cert_64921 : Cert := ⟨64921, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (541, 1, cert_541)]⟩
def cert_64927 : Cert := ⟨64927, 3, [(2, 1, cert_2), (3, 2, cert_3), (3607, 1, cert_3607)]⟩
def cert_64937 : Cert := ⟨64937, 3, [(2, 3, cert_2), (8117, 1, cert_8117)]⟩
def cert_64951 : Cert := ⟨64951, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (433, 1, cert_433)]⟩
def cert_64997 : Cert := ⟨64997, 2, [(2, 2, cert_2), (16249, 1, cert_16249)]⟩
def cert_65003 : Cert := ⟨65003, 5, [(2, 1, cert_2), (7, 1, cert_7), (4643, 1, cert_4643)]⟩
def cert_65011 : Cert := ⟨65011, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (197, 1, cert_197)]⟩
def cert_65027 : Cert := ⟨65027, 2, [(2, 1, cert_2), (13, 1, cert_13), (41, 1, cert_41), (61, 1, cert_61)]⟩
def cert_65029 : Cert := ⟨65029, 2, [(2, 2, cert_2), (3, 1, cert_3), (5419, 1, cert_5419)]⟩
def cert_65033 : Cert := ⟨65033, 3, [(2, 3, cert_2), (11, 1, cert_11), (739, 1, cert_739)]⟩
def cert_65053 : Cert := ⟨65053, 5, [(2, 2, cert_2), (3, 2, cert_3), (13, 1, cert_13), (139, 1, cert_139)]⟩
def cert_65063 : Cert := ⟨65063, 5, [(2, 1, cert_2), (32531, 1, cert_32531)]⟩
def cert_65071 : Cert := ⟨65071, 3, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (241, 1, cert_241)]⟩
def cert_65089 : Cert := ⟨65089, 7, [(2, 6, cert_2), (3, 2, cert_3), (113, 1, cert_113)]⟩
def cert_65099 : Cert := ⟨65099, 2, [(2, 1, cert_2), (11, 2, cert_11), (269, 1, cert_269)]⟩
def cert_65111 : Cert := ⟨65111, 7, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (383, 1, cert_383)]⟩
def cert_65119 : Cert := ⟨65119, 3, [(2, 1, cert_2), (3, 1, cert_3), (10853, 1, cert_10853)]⟩
def cert_65123 : Cert := ⟨65123, 2, [(2, 1, cert_2), (32561, 1, cert_32561)]⟩
def cert_65129 : Cert := ⟨65129, 3, [(2, 3, cert_2), (7, 1, cert_7), (1163, 1, cert_1163)]⟩
def cert_65141 : Cert := ⟨65141, 2, [(2, 2, cert_2), (5, 1, cert_5), (3257, 1, cert_3257)]⟩
def cert_65147 : Cert := ⟨65147, 2, [(2, 1, cert_2), (32573, 1, cert_32573)]⟩
def cert_65167 : Cert := ⟨65167, 5, [(2, 1, cert_2), (3, 1, cert_3), (10861, 1, cert_10861)]⟩
def cert_65171 : Cert := ⟨65171, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 3, cert_7), (19, 1, cert_19)]⟩
def cert_65173 : Cert := ⟨65173, 2, [(2, 2, cert_2), (3, 1, cert_3), (5431, 1, cert_5431)]⟩
def cert_65179 : Cert := ⟨65179, 2, [(2, 1, cert_2), (3, 3, cert_3), (17, 1, cert_17), (71, 1, cert_71)]⟩
def cert_65183 : Cert := ⟨65183, 5, [(2, 1, cert_2), (13, 1, cert_13), (23, 1, cert_23), (109, 1, cert_109)]⟩
def cert_65203 : Cert := ⟨65203, 2, [(2, 1, cert_2), (3, 1, cert_3), (10867, 1, cert_10867)]⟩
def cert_65257 : Cert := ⟨65257, 5, [(2, 3, cert_2), (3, 1, cert_3), (2719, 1, cert_2719)]⟩
def cert_65267 : Cert := ⟨65267, 2, [(2, 1, cert_2), (32633, 1, cert_32633)]⟩
def cert_65269 : Cert := ⟨65269, 2, [(2, 2, cert_2), (3, 2, cert_3), (7, 2, cert_7), (37, 1, cert_37)]⟩
def cert_65287 : Cert := ⟨65287, 3, [(2, 1, cert_2), (3, 4, cert_3), (13, 1, cert_13), (31, 1, cert_31)]⟩
def cert_65293 : Cert := ⟨65293, 2, [(2, 2, cert_2), (3, 1, cert_3), (5441, 1, cert_5441)]⟩
def cert_65309 : Cert := ⟨65309, 2, [(2, 2, cert_2), (29, 1, cert_29), (563, 1, cert_563)]⟩
def cert_65323 : Cert := ⟨65323, 2, [(2, 1, cert_2), (3, 2, cert_3), (19, 1, cert_19), (191, 1, cert_191)]⟩
def cert_65327 : Cert := ⟨65327, 5, [(2, 1, cert_2), (89, 1, cert_89), (367, 1, cert_367)]⟩
def cert_65353 : Cert := ⟨65353, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (389, 1, cert_389)]⟩
def cert_65357 : Cert := ⟨65357, 2, [(2, 2, cert_2), (16339, 1, cert_16339)]⟩
def cert_65371 : Cert := ⟨65371, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2179, 1, cert_2179)]⟩
def cert_65381 : Cert := ⟨65381, 3, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (467, 1, cert_467)]⟩
def cert_65393 : Cert := ⟨65393, 3, [(2, 4, cert_2), (61, 1, cert_61), (67, 1, cert_67)]⟩
def cert_65407 : Cert := ⟨65407, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (991, 1, cert_991)]⟩
def cert_65413 : Cert := ⟨65413, 5, [(2, 2, cert_2), (3, 2, cert_3), (23, 1, cert_23), (79, 1, cert_79)]⟩
def cert_65419 : Cert := ⟨65419, 3, [(2, 1, cert_2), (3, 1, cert_3), (10903, 1, cert_10903)]⟩
def cert_65437 : Cert := ⟨65437, 6, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 1, cert_19), (41, 1, cert_41)]⟩
def cert_65447 : Cert := ⟨65447, 5, [(2, 1, cert_2), (43, 1, cert_43), (761, 1, cert_761)]⟩
def cert_65449 : Cert := ⟨65449, 11, [(2, 3, cert_2), (3, 4, cert_3), (101, 1, cert_101)]⟩
def cert_65479 : Cert := ⟨65479, 7, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1559, 1, cert_1559)]⟩
def cert_65521 : Cert := ⟨65521, 17, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_65537 : Cert := ⟨65537, 3, [(2, 16, cert_2)]⟩
def cert_65539 : Cert := ⟨65539, 2, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (331, 1, cert_331)]⟩
def cert_65543 : Cert := ⟨65543, 5, [(2, 1, cert_2), (32771, 1, cert_32771)]⟩
def cert_65551 : Cert := ⟨65551, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (19, 1, cert_19), (23, 1, cert_23)]⟩
def cert_65557 : Cert := ⟨65557, 5, [(2, 2, cert_2), (3, 3, cert_3), (607, 1, cert_607)]⟩
def cert_65563 : Cert := ⟨65563, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (223, 1, cert_223)]⟩
def cert_65579 : Cert := ⟨65579, 2, [(2, 1, cert_2), (32789, 1, cert_32789)]⟩
def cert_65581 : Cert := ⟨65581, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1093, 1, cert_1093)]⟩
def cert_65587 : Cert := ⟨65587, 2, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (643, 1, cert_643)]⟩
def cert_65609 : Cert := ⟨65609, 3, [(2, 3, cert_2), (59, 1, cert_59), (139, 1, cert_139)]⟩
def cert_65617 : Cert := ⟨65617, 13, [(2, 4, cert_2), (3, 1, cert_3), (1367, 1, cert_1367)]⟩
def cert_65629 : Cert := ⟨65629, 2, [(2, 2, cert_2), (3, 2, cert_3), (1823, 1, cert_1823)]⟩
def cert_65633 : Cert := ⟨65633, 3, [(2, 5, cert_2), (7, 1, cert_7), (293, 1, cert_293)]⟩
def cert_65647 : Cert := ⟨65647, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (521, 1, cert_521)]⟩
def cert_65651 : Cert := ⟨65651, 2, [(2, 1, cert_2), (5, 2, cert_5), (13, 1, cert_13), (101, 1, cert_101)]⟩
def cert_65657 : Cert := ⟨65657, 3, [(2, 3, cert_2), (29, 1, cert_29), (283, 1, cert_283)]⟩
def cert_65677 : Cert := ⟨65677, 2, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (421, 1, cert_421)]⟩
def cert_65687 : Cert := ⟨65687, 5, [(2, 1, cert_2), (32843, 1, cert_32843)]⟩
def cert_65699 : Cert := ⟨65699, 2, [(2, 1, cert_2), (107, 1, cert_107), (307, 1, cert_307)]⟩
def cert_65707 : Cert := ⟨65707, 2, [(2, 1, cert_2), (3, 1, cert_3), (47, 1, cert_47), (233, 1, cert_233)]⟩
def cert_65713 : Cert := ⟨65713, 10, [(2, 4, cert_2), (3, 1, cert_3), (37, 2, cert_37)]⟩
def cert_65717 : Cert := ⟨65717, 2, [(2, 2, cert_2), (7, 1, cert_7), (2347, 1, cert_2347)]⟩
def cert_65719 : Cert := ⟨65719, 3, [(2, 1, cert_2), (3, 3, cert_3), (1217, 1, cert_1217)]⟩
def cert_65729 : Cert := ⟨65729, 3, [(2, 6, cert_2), (13, 1, cert_13), (79, 1, cert_79)]⟩
def cert_65731 : Cert := ⟨65731, 10, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (313, 1, cert_313)]⟩
def cert_65761 : Cert := ⟨65761, 7, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (137, 1, cert_137)]⟩
def cert_65777 : Cert := ⟨65777, 3, [(2, 4, cert_2), (4111, 1, cert_4111)]⟩
def cert_65789 : Cert := ⟨65789, 2, [(2, 2, cert_2), (16447, 1, cert_16447)]⟩
def cert_65809 : Cert := ⟨65809, 11, [(2, 4, cert_2), (3, 2, cert_3), (457, 1, cert_457)]⟩
def cert_65827 : Cert := ⟨65827, 2, [(2, 1, cert_2), (3, 3, cert_3), (23, 1, cert_23), (53, 1, cert_53)]⟩
def cert_65831 : Cert := ⟨65831, 31, [(2, 1, cert_2), (5, 1, cert_5), (29, 1, cert_29), (227, 1, cert_227)]⟩
def cert_65837 : Cert := ⟨65837, 2, [(2, 2, cert_2), (109, 1, cert_109), (151, 1, cert_151)]⟩
def cert_65839 : Cert := ⟨65839, 3, [(2, 1, cert_2), (3, 1, cert_3), (10973, 1, cert_10973)]⟩
def cert_65843 : Cert := ⟨65843, 2, [(2, 1, cert_2), (7, 1, cert_7), (4703, 1, cert_4703)]⟩
def cert_65851 : Cert := ⟨65851, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (439, 1, cert_439)]⟩
def cert_65867 : Cert := ⟨65867, 2, [(2, 1, cert_2), (32933, 1, cert_32933)]⟩
def cert_65881 : Cert := ⟨65881, 11, [(2, 3, cert_2), (3, 3, cert_3), (5, 1, cert_5), (61, 1, cert_61)]⟩
def cert_65899 : Cert := ⟨65899, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (523, 1, cert_523)]⟩
def cert_65921 : Cert := ⟨65921, 3, [(2, 7, cert_2), (5, 1, cert_5), (103, 1, cert_103)]⟩
def cert_65927 : Cert := ⟨65927, 5, [(2, 1, cert_2), (7, 1, cert_7), (17, 1, cert_17), (277, 1, cert_277)]⟩
def cert_65929 : Cert := ⟨65929, 7, [(2, 3, cert_2), (3, 1, cert_3), (41, 1, cert_41), (67, 1, cert_67)]⟩
def cert_65951 : Cert := ⟨65951, 13, [(2, 1, cert_2), (5, 2, cert_5), (1319, 1, cert_1319)]⟩
def cert_65957 : Cert := ⟨65957, 2, [(2, 2, cert_2), (11, 1, cert_11), (1499, 1, cert_1499)]⟩
def cert_65963 : Cert := ⟨65963, 2, [(2, 1, cert_2), (13, 1, cert_13), (43, 1, cert_43), (59, 1, cert_59)]⟩
def cert_65981 : Cert := ⟨65981, 2, [(2, 2, cert_2), (5, 1, cert_5), (3299, 1, cert_3299)]⟩
def cert_65983 : Cert := ⟨65983, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1571, 1, cert_1571)]⟩
def cert_65993 : Cert := ⟨65993, 3, [(2, 3, cert_2), (73, 1, cert_73), (113, 1, cert_113)]⟩
def cert_66029 : Cert := ⟨66029, 2, [(2, 2, cert_2), (17, 1, cert_17), (971, 1, cert_971)]⟩
def cert_66037 : Cert := ⟨66037, 2, [(2, 2, cert_2), (3, 1, cert_3), (5503, 1, cert_5503)]⟩
def cert_66041 : Cert := ⟨66041, 3, [(2, 3, cert_2), (5, 1, cert_5), (13, 1, cert_13), (127, 1, cert_127)]⟩
def cert_66047 : Cert := ⟨66047, 5, [(2, 1, cert_2), (33023, 1, cert_33023)]⟩
def cert_66067 : Cert := ⟨66067, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 2, cert_11), (13, 1, cert_13)]⟩
def cert_66071 : Cert := ⟨66071, 22, [(2, 1, cert_2), (5, 1, cert_5), (6607, 1, cert_6607)]⟩
def cert_66083 : Cert := ⟨66083, 2, [(2, 1, cert_2), (19, 1, cert_19), (37, 1, cert_37), (47, 1, cert_47)]⟩
def cert_66089 : Cert := ⟨66089, 3, [(2, 3, cert_2), (11, 1, cert_11), (751, 1, cert_751)]⟩
def cert_66103 : Cert := ⟨66103, 3, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (479, 1, cert_479)]⟩
def cert_66107 : Cert := ⟨66107, 2, [(2, 1, cert_2), (33053, 1, cert_33053)]⟩
def cert_66109 : Cert := ⟨66109, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (787, 1, cert_787)]⟩
def cert_66137 : Cert := ⟨66137, 3, [(2, 3, cert_2), (7, 1, cert_7), (1181, 1, cert_1181)]⟩
def cert_66161 : Cert := ⟨66161, 3, [(2, 4, cert_2), (5, 1, cert_5), (827, 1, cert_827)]⟩
def cert_66173 : Cert := ⟨66173, 2, [(2, 2, cert_2), (71, 1, cert_71), (233, 1, cert_233)]⟩
def cert_66179 : Cert := ⟨66179, 2, [(2, 1, cert_2), (7, 1, cert_7), (29, 1, cert_29), (163, 1, cert_163)]⟩
def cert_66191 : Cert := ⟨66191, 11, [(2, 1, cert_2), (5, 1, cert_5), (6619, 1, cert_6619)]⟩
def cert_66221 : Cert := ⟨66221, 2, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (11, 1, cert_11), (43, 1, cert_43)]⟩
def cert_66271 : Cert := ⟨66271, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (47, 2, cert_47)]⟩
def cert_66293 : Cert := ⟨66293, 2, [(2, 2, cert_2), (16573, 1, cert_16573)]⟩
def cert_66301 : Cert := ⟨66301, 22, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_66337 : Cert := ⟨66337, 5, [(2, 5, cert_2), (3, 1, cert_3), (691, 1, cert_691)]⟩
def cert_66343 : Cert := ⟨66343, 5, [(2, 1, cert_2), (3, 1, cert_3), (11057, 1, cert_11057)]⟩
def cert_66347 : Cert := ⟨66347, 2, [(2, 1, cert_2), (7, 2, cert_7), (677, 1, cert_677)]⟩
def cert_66359 : Cert := ⟨66359, 13, [(2, 1, cert_2), (33179, 1, cert_33179)]⟩
def cert_66361 : Cert := ⟨66361, 17, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (79, 1, cert_79)]⟩
def cert_66373 : Cert := ⟨66373, 2, [(2, 2, cert_2), (3, 1, cert_3), (5531, 1, cert_5531)]⟩
def cert_66403 : Cert := ⟨66403, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (17, 1, cert_17), (31, 1, cert_31)]⟩
def cert_66413 : Cert := ⟨66413, 2, [(2, 2, cert_2), (16603, 1, cert_16603)]⟩
def cert_66431 : Cert := ⟨66431, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13), (73, 1, cert_73)]⟩
def cert_66449 : Cert := ⟨66449, 3, [(2, 4, cert_2), (4153, 1, cert_4153)]⟩
def cert_66457 : Cert := ⟨66457, 5, [(2, 3, cert_2), (3, 2, cert_3), (13, 1, cert_13), (71, 1, cert_71)]⟩
def cert_66463 : Cert := ⟨66463, 10, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (19, 1, cert_19), (53, 1, cert_53)]⟩
def cert_66499 : Cert := ⟨66499, 2, [(2, 1, cert_2), (3, 1, cert_3), (11083, 1, cert_11083)]⟩
def cert_66509 : Cert := ⟨66509, 2, [(2, 2, cert_2), (13, 1, cert_13), (1279, 1, cert_1279)]⟩
def cert_66523 : Cert := ⟨66523, 2, [(2, 1, cert_2), (3, 1, cert_3), (11087, 1, cert_11087)]⟩
def cert_66529 : Cert := ⟨66529, 19, [(2, 5, cert_2), (3, 3, cert_3), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_66533 : Cert := ⟨66533, 2, [(2, 2, cert_2), (16633, 1, cert_16633)]⟩
def cert_66541 : Cert := ⟨66541, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1109, 1, cert_1109)]⟩
def cert_66553 : Cert := ⟨66553, 10, [(2, 3, cert_2), (3, 1, cert_3), (47, 1, cert_47), (59, 1, cert_59)]⟩
def cert_66569 : Cert := ⟨66569, 3, [(2, 3, cert_2), (53, 1, cert_53), (157, 1, cert_157)]⟩
def cert_66571 : Cert := ⟨66571, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (317, 1, cert_317)]⟩
def cert_66587 : Cert := ⟨66587, 2, [(2, 1, cert_2), (13, 2, cert_13), (197, 1, cert_197)]⟩
def cert_66593 : Cert := ⟨66593, 3, [(2, 5, cert_2), (2081, 1, cert_2081)]⟩
def cert_66601 : Cert := ⟨66601, 7, [(2, 3, cert_2), (3, 2, cert_3), (5, 2, cert_5), (37, 1, cert_37)]⟩
def cert_66617 : Cert := ⟨66617, 3, [(2, 3, cert_2), (11, 1, cert_11), (757, 1, cert_757)]⟩
def cert_66629 : Cert := ⟨66629, 2, [(2, 2, cert_2), (16657, 1, cert_16657)]⟩
def cert_66643 : Cert := ⟨66643, 2, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (383, 1, cert_383)]⟩
def cert_66653 : Cert := ⟨66653, 2, [(2, 2, cert_2), (19, 1, cert_19), (877, 1, cert_877)]⟩
def cert_66683 : Cert := ⟨66683, 5, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (433, 1, cert_433)]⟩
def cert_66701 : Cert := ⟨66701, 3, [(2, 2, cert_2), (5, 2, cert_5), (23, 1, cert_23), (29, 1, cert_29)]⟩
def cert_66713 : Cert := ⟨66713, 3, [(2, 3, cert_2), (31, 1, cert_31), (269, 1, cert_269)]⟩
def cert_66721 : Cert := ⟨66721, 13, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (139, 1, cert_139)]⟩
def cert_66733 : Cert := ⟨66733, 2, [(2, 2, cert_2), (3, 1, cert_3), (67, 1, cert_67), (83, 1, cert_83)]⟩
def cert_66739 : Cert := ⟨66739, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (227, 1, cert_227)]⟩
def cert_66749 : Cert := ⟨66749, 3, [(2, 2, cert_2), (11, 1, cert_11), (37, 1, cert_37), (41, 1, cert_41)]⟩
def cert_66751 : Cert := ⟨66751, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 3, cert_5), (89, 1, cert_89)]⟩
def cert_66763 : Cert := ⟨66763, 3, [(2, 1, cert_2), (3, 2, cert_3), (3709, 1, cert_3709)]⟩
def cert_66791 : Cert := ⟨66791, 7, [(2, 1, cert_2), (5, 1, cert_5), (6679, 1, cert_6679)]⟩
def cert_66797 : Cert := ⟨66797, 2, [(2, 2, cert_2), (16699, 1, cert_16699)]⟩
def cert_66809 : Cert := ⟨66809, 6, [(2, 3, cert_2), (7, 1, cert_7), (1193, 1, cert_1193)]⟩
def cert_66821 : Cert := ⟨66821, 2, [(2, 2, cert_2), (5, 1, cert_5), (13, 1, cert_13), (257, 1, cert_257)]⟩
def cert_66841 : Cert := ⟨66841, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (557, 1, cert_557)]⟩
def cert_66853 : Cert := ⟨66853, 2, [(2, 2, cert_2), (3, 3, cert_3), (619, 1, cert_619)]⟩
def cert_66863 : Cert := ⟨66863, 5, [(2, 1, cert_2), (101, 1, cert_101), (331, 1, cert_331)]⟩
def cert_66877 : Cert := ⟨66877, 5, [(2, 2, cert_2), (3, 1, cert_3), (5573, 1, cert_5573)]⟩
def cert_66883 : Cert := ⟨66883, 2, [(2, 1, cert_2), (3, 1, cert_3), (71, 1, cert_71), (157, 1, cert_157)]⟩
def cert_66919 : Cert := ⟨66919, 6, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (587, 1, cert_587)]⟩
def cert_66931 : Cert := ⟨66931, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (97, 1, cert_97)]⟩
def cert_66943 : Cert := ⟨66943, 3, [(2, 1, cert_2), (3, 2, cert_3), (3719, 1, cert_3719)]⟩
def cert_66947 : Cert := ⟨66947, 2, [(2, 1, cert_2), (11, 1, cert_11), (17, 1, cert_17), (179, 1, cert_179)]⟩
def cert_66949 : Cert := ⟨66949, 10, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (797, 1, cert_797)]⟩
def cert_66959 : Cert := ⟨66959, 7, [(2, 1, cert_2), (33479, 1, cert_33479)]⟩
def cert_66973 : Cert := ⟨66973, 2, [(2, 2, cert_2), (3, 1, cert_3), (5581, 1, cert_5581)]⟩
def cert_66977 : Cert := ⟨66977, 5, [(2, 5, cert_2), (7, 1, cert_7), (13, 1, cert_13), (23, 1, cert_23)]⟩
def cert_67003 : Cert := ⟨67003, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (859, 1, cert_859)]⟩
def cert_67021 : Cert := ⟨67021, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1117, 1, cert_1117)]⟩
def cert_67033 : Cert := ⟨67033, 5, [(2, 3, cert_2), (3, 2, cert_3), (7, 2, cert_7), (19, 1, cert_19)]⟩
def cert_67043 : Cert := ⟨67043, 2, [(2, 1, cert_2), (33521, 1, cert_33521)]⟩
def cert_67049 : Cert := ⟨67049, 3, [(2, 3, cert_2), (17, 2, cert_17), (29, 1, cert_29)]⟩
def cert_67073 : Cert := ⟨67073, 3, [(2, 9, cert_2), (131, 1, cert_131)]⟩
def cert_67079 : Cert := ⟨67079, 11, [(2, 1, cert_2), (11, 1, cert_11), (3049, 1, cert_3049)]⟩
def cert_67103 : Cert := ⟨67103, 5, [(2, 1, cert_2), (7, 1, cert_7), (4793, 1, cert_4793)]⟩
def cert_67121 : Cert := ⟨67121, 6, [(2, 4, cert_2), (5, 1, cert_5), (839, 1, cert_839)]⟩
def cert_67129 : Cert := ⟨67129, 7, [(2, 3, cert_2), (3, 1, cert_3), (2797, 1, cert_2797)]⟩
def cert_67139 : Cert := ⟨67139, 2, [(2, 1, cert_2), (33569, 1, cert_33569)]⟩
def cert_67153 : Cert := ⟨67153, 5, [(2, 4, cert_2), (3, 1, cert_3), (1399, 1, cert_1399)]⟩
def cert_67157 : Cert := ⟨67157, 2, [(2, 2, cert_2), (103, 1, cert_103), (163, 1, cert_163)]⟩
def cert_67169 : Cert := ⟨67169, 3, [(2, 5, cert_2), (2099, 1, cert_2099)]⟩
def cert_67181 : Cert := ⟨67181, 2, [(2, 2, cert_2), (5, 1, cert_5), (3359, 1, cert_3359)]⟩
def cert_67187 : Cert := ⟨67187, 2, [(2, 1, cert_2), (7, 1, cert_7), (4799, 1, cert_4799)]⟩
def cert_67189 : Cert := ⟨67189, 6, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (509, 1, cert_509)]⟩
def cert_67211 : Cert := ⟨67211, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (13, 1, cert_13), (47, 1, cert_47)]⟩
def cert_67213 : Cert := ⟨67213, 2, [(2, 2, cert_2), (3, 2, cert_3), (1867, 1, cert_1867)]⟩
def cert_67217 : Cert := ⟨67217, 3, [(2, 4, cert_2), (4201, 1, cert_4201)]⟩
def cert_67219 : Cert := ⟨67219, 11, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (659, 1, cert_659)]⟩
def cert_67231 : Cert := ⟨67231, 3, [(2, 1, cert_2), (3, 4, cert_3), (5, 1, cert_5), (83, 1, cert_83)]⟩
def cert_67247 : Cert := ⟨67247, 5, [(2, 1, cert_2), (33623, 1, cert_33623)]⟩
def cert_67261 : Cert := ⟨67261, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 1, cert_19), (59, 1, cert_59)]⟩
def cert_67271 : Cert := ⟨67271, 14, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (31, 2, cert_31)]⟩
def cert_67273 : Cert := ⟨67273, 7, [(2, 3, cert_2), (3, 1, cert_3), (2803, 1, cert_2803)]⟩
def cert_67307 : Cert := ⟨67307, 2, [(2, 1, cert_2), (73, 1, cert_73), (461, 1, cert_461)]⟩
def cert_67339 : Cert := ⟨67339, 3, [(2, 1, cert_2), (3, 3, cert_3), (29, 1, cert_29), (43, 1, cert_43)]⟩
def cert_67349 : Cert := ⟨67349, 2, [(2, 2, cert_2), (113, 1, cert_113), (149, 1, cert_149)]⟩
def cert_67369 : Cert := ⟨67369, 19, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (401, 1, cert_401)]⟩
def cert_67391 : Cert := ⟨67391, 7, [(2, 1, cert_2), (5, 1, cert_5), (23, 1, cert_23), (293, 1, cert_293)]⟩
def cert_67399 : Cert := ⟨67399, 3, [(2, 1, cert_2), (3, 1, cert_3), (47, 1, cert_47), (239, 1, cert_239)]⟩
def cert_67409 : Cert := ⟨67409, 3, [(2, 4, cert_2), (11, 1, cert_11), (383, 1, cert_383)]⟩
def cert_67421 : Cert := ⟨67421, 2, [(2, 2, cert_2), (5, 1, cert_5), (3371, 1, cert_3371)]⟩
def cert_67427 : Cert := ⟨67427, 2, [(2, 1, cert_2), (33713, 1, cert_33713)]⟩
def cert_67433 : Cert := ⟨67433, 3, [(2, 3, cert_2), (8429, 1, cert_8429)]⟩
def cert_67453 : Cert := ⟨67453, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (73, 1, cert_73)]⟩
def cert_67477 : Cert := ⟨67477, 2, [(2, 2, cert_2), (3, 1, cert_3), (5623, 1, cert_5623)]⟩
def cert_67481 : Cert := ⟨67481, 3, [(2, 3, cert_2), (5, 1, cert_5), (7, 1, cert_7), (241, 1, cert_241)]⟩
def cert_67489 : Cert := ⟨67489, 23, [(2, 5, cert_2), (3, 1, cert_3), (19, 1, cert_19), (37, 1, cert_37)]⟩
def cert_67493 : Cert := ⟨67493, 2, [(2, 2, cert_2), (47, 1, cert_47), (359, 1, cert_359)]⟩
def cert_67499 : Cert := ⟨67499, 2, [(2, 1, cert_2), (33749, 1, cert_33749)]⟩
def cert_67523 : Cert := ⟨67523, 2, [(2, 1, cert_2), (7, 2, cert_7), (13, 1, cert_13), (53, 1, cert_53)]⟩
def cert_67531 : Cert := ⟨67531, 10, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2251, 1, cert_2251)]⟩
def cert_67537 : Cert := ⟨67537, 5, [(2, 4, cert_2), (3, 2, cert_3), (7, 1, cert_7), (67, 1, cert_67)]⟩
def cert_67547 : Cert := ⟨67547, 2, [(2, 1, cert_2), (33773, 1, cert_33773)]⟩
def cert_67559 : Cert := ⟨67559, 7, [(2, 1, cert_2), (17, 1, cert_17), (1987, 1, cert_1987)]⟩
def cert_67567 : Cert := ⟨67567, 3, [(2, 1, cert_2), (3, 1, cert_3), (11261, 1, cert_11261)]⟩
def cert_67577 : Cert := ⟨67577, 3, [(2, 3, cert_2), (8447, 1, cert_8447)]⟩
def cert_67579 : Cert := ⟨67579, 7, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1609, 1, cert_1609)]⟩
def cert_67589 : Cert := ⟨67589, 2, [(2, 2, cert_2), (61, 1, cert_61), (277, 1, cert_277)]⟩
def cert_67601 : Cert := ⟨67601, 3, [(2, 4, cert_2), (5, 2, cert_5), (13, 2, cert_13)]⟩
def cert_67619 : Cert := ⟨67619, 2, [(2, 1, cert_2), (33809, 1, cert_33809)]⟩
def cert_67631 : Cert := ⟨67631, 7, [(2, 1, cert_2), (5, 1, cert_5), (6763, 1, cert_6763)]⟩
def cert_67679 : Cert := ⟨67679, 19, [(2, 1, cert_2), (13, 1, cert_13), (19, 1, cert_19), (137, 1, cert_137)]⟩
def cert_67699 : Cert := ⟨67699, 2, [(2, 1, cert_2), (3, 2, cert_3), (3761, 1, cert_3761)]⟩
def cert_67709 : Cert := ⟨67709, 2, [(2, 2, cert_2), (16927, 1, cert_16927)]⟩
def cert_67723 : Cert := ⟨67723, 5, [(2, 1, cert_2), (3, 1, cert_3), (11287, 1, cert_11287)]⟩
def cert_67733 : Cert := ⟨67733, 2, [(2, 2, cert_2), (7, 1, cert_7), (41, 1, cert_41), (59, 1, cert_59)]⟩
def cert_67741 : Cert := ⟨67741, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1129, 1, cert_1129)]⟩
def cert_67751 : Cert := ⟨67751, 13, [(2, 1, cert_2), (5, 3, cert_5), (271, 1, cert_271)]⟩
def cert_67757 : Cert := ⟨67757, 3, [(2, 2, cert_2), (13, 1, cert_13), (1303, 1, cert_1303)]⟩
def cert_67763 : Cert := ⟨67763, 2, [(2, 1, cert_2), (17, 1, cert_17), (1993, 1, cert_1993)]⟩
def cert_67777 : Cert := ⟨67777, 5, [(2, 6, cert_2), (3, 1, cert_3), (353, 1, cert_353)]⟩
def cert_67783 : Cert := ⟨67783, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (13, 1, cert_13), (79, 1, cert_79)]⟩
def cert_67789 : Cert := ⟨67789, 6, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (269, 1, cert_269)]⟩
def cert_67807 : Cert := ⟨67807, 3, [(2, 1, cert_2), (3, 2, cert_3), (3767, 1, cert_3767)]⟩
def cert_67819 : Cert := ⟨67819, 10, [(2, 1, cert_2), (3, 1, cert_3), (89, 1, cert_89), (127, 1, cert_127)]⟩
def cert_67829 : Cert := ⟨67829, 2, [(2, 2, cert_2), (31, 1, cert_31), (547, 1, cert_547)]⟩
def cert_67843 : Cert := ⟨67843, 14, [(2, 1, cert_2), (3, 2, cert_3), (3769, 1, cert_3769)]⟩
def cert_67853 : Cert := ⟨67853, 2, [(2, 2, cert_2), (16963, 1, cert_16963)]⟩
def cert_67867 : Cert := ⟨67867, 2, [(2, 1, cert_2), (3, 1, cert_3), (11311, 1, cert_11311)]⟩
def cert_67883 : Cert := ⟨67883, 2, [(2, 1, cert_2), (33941, 1, cert_33941)]⟩
def cert_67891 : Cert := ⟨67891, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (31, 1, cert_31), (73, 1, cert_73)]⟩
def cert_67927 : Cert := ⟨67927, 3, [(2, 1, cert_2), (3, 1, cert_3), (11321, 1, cert_11321)]⟩
def cert_67931 : Cert := ⟨67931, 6, [(2, 1, cert_2), (5, 1, cert_5), (6793, 1, cert_6793)]⟩
def cert_67933 : Cert := ⟨67933, 2, [(2, 2, cert_2), (3, 3, cert_3), (17, 1, cert_17), (37, 1, cert_37)]⟩
def cert_67939 : Cert := ⟨67939, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 2, cert_13), (67, 1, cert_67)]⟩
def cert_67943 : Cert := ⟨67943, 5, [(2, 1, cert_2), (7, 1, cert_7), (23, 1, cert_23), (211, 1, cert_211)]⟩
def cert_67957 : Cert := ⟨67957, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (809, 1, cert_809)]⟩
def cert_67961 : Cert := ⟨67961, 3, [(2, 3, cert_2), (5, 1, cert_5), (1699, 1, cert_1699)]⟩
def cert_67967 : Cert := ⟨67967, 5, [(2, 1, cert_2), (17, 1, cert_17), (1999, 1, cert_1999)]⟩
def cert_67979 : Cert := ⟨67979, 2, [(2, 1, cert_2), (41, 1, cert_41), (829, 1, cert_829)]⟩
def cert_67993 : Cert := ⟨67993, 5, [(2, 3, cert_2), (3, 1, cert_3), (2833, 1, cert_2833)]⟩
def cert_68023 : Cert := ⟨68023, 3, [(2, 1, cert_2), (3, 2, cert_3), (3779, 1, cert_3779)]⟩
def cert_68041 : Cert := ⟨68041, 22, [(2, 3, cert_2), (3, 5, cert_3), (5, 1, cert_5), (7, 1, cert_7)]⟩
def cert_68053 : Cert := ⟨68053, 5, [(2, 2, cert_2), (3, 1, cert_3), (53, 1, cert_53), (107, 1, cert_107)]⟩
def cert_68059 : Cert := ⟨68059, 2, [(2, 1, cert_2), (3, 2, cert_3), (19, 1, cert_19), (199, 1, cert_199)]⟩
def cert_68087 : Cert := ⟨68087, 5, [(2, 1, cert_2), (59, 1, cert_59), (577, 1, cert_577)]⟩
def cert_68099 : Cert := ⟨68099, 2, [(2, 1, cert_2), (79, 1, cert_79), (431, 1, cert_431)]⟩
def cert_68111 : Cert := ⟨68111, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 2, cert_7), (139, 1, cert_139)]⟩
def cert_68113 : Cert := ⟨68113, 5, [(2, 4, cert_2), (3, 2, cert_3), (11, 1, cert_11), (43, 1, cert_43)]⟩
def cert_68141 : Cert := ⟨68141, 3, [(2, 2, cert_2), (5, 1, cert_5), (3407, 1, cert_3407)]⟩
def cert_68147 : Cert := ⟨68147, 2, [(2, 1, cert_2), (13, 1, cert_13), (2621, 1, cert_2621)]⟩
def cert_68161 : Cert := ⟨68161, 13, [(2, 6, cert_2), (3, 1, cert_3), (5, 1, cert_5), (71, 1, cert_71)]⟩
def cert_68171 : Cert := ⟨68171, 2, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (401, 1, cert_401)]⟩
def cert_68207 : Cert := ⟨68207, 5, [(2, 1, cert_2), (67, 1, cert_67), (509, 1, cert_509)]⟩
def cert_68209 : Cert := ⟨68209, 13, [(2, 4, cert_2), (3, 1, cert_3), (7, 2, cert_7), (29, 1, cert_29)]⟩
def cert_68219 : Cert := ⟨68219, 2, [(2, 1, cert_2), (23, 1, cert_23), (1483, 1, cert_1483)]⟩
def cert_68227 : Cert := ⟨68227, 2, [(2, 1, cert_2), (3, 1, cert_3), (83, 1, cert_83), (137, 1, cert_137)]⟩
def cert_68239 : Cert := ⟨68239, 3, [(2, 1, cert_2), (3, 2, cert_3), (17, 1, cert_17), (223, 1, cert_223)]⟩
def cert_68261 : Cert := ⟨68261, 2, [(2, 2, cert_2), (5, 1, cert_5), (3413, 1, cert_3413)]⟩
def cert_68279 : Cert := ⟨68279, 7, [(2, 1, cert_2), (7, 1, cert_7), (4877, 1, cert_4877)]⟩
def cert_68281 : Cert := ⟨68281, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (569, 1, cert_569)]⟩
def cert_68311 : Cert := ⟨68311, 6, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (11, 1, cert_11), (23, 1, cert_23)]⟩
def cert_68329 : Cert := ⟨68329, 11, [(2, 3, cert_2), (3, 2, cert_3), (13, 1, cert_13), (73, 1, cert_73)]⟩
def cert_68351 : Cert := ⟨68351, 17, [(2, 1, cert_2), (5, 2, cert_5), (1367, 1, cert_1367)]⟩
def cert_68399 : Cert := ⟨68399, 7, [(2, 1, cert_2), (11, 1, cert_11), (3109, 1, cert_3109)]⟩
def cert_68437 : Cert := ⟨68437, 2, [(2, 2, cert_2), (3, 2, cert_3), (1901, 1, cert_1901)]⟩
def cert_68447 : Cert := ⟨68447, 5, [(2, 1, cert_2), (7, 1, cert_7), (4889, 1, cert_4889)]⟩
def cert_68449 : Cert := ⟨68449, 7, [(2, 5, cert_2), (3, 1, cert_3), (23, 1, cert_23), (31, 1, cert_31)]⟩
def cert_68477 : Cert := ⟨68477, 2, [(2, 2, cert_2), (17, 1, cert_17), (19, 1, cert_19), (53, 1, cert_53)]⟩
def cert_68483 : Cert := ⟨68483, 2, [(2, 1, cert_2), (97, 1, cert_97), (353, 1, cert_353)]⟩
def cert_68489 : Cert := ⟨68489, 3, [(2, 3, cert_2), (7, 1, cert_7), (1223, 1, cert_1223)]⟩
def cert_68491 : Cert := ⟨68491, 10, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (761, 1, cert_761)]⟩
def cert_68501 : Cert := ⟨68501, 3, [(2, 2, cert_2), (5, 3, cert_5), (137, 1, cert_137)]⟩
def cert_68507 : Cert := ⟨68507, 2, [(2, 1, cert_2), (34253, 1, cert_34253)]⟩
def cert_68521 : Cert := ⟨68521, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (571, 1, cert_571)]⟩
def cert_68539 : Cert := ⟨68539, 2, [(2, 1, cert_2), (3, 1, cert_3), (11423, 1, cert_11423)]⟩
def cert_68543 : Cert := ⟨68543, 5, [(2, 1, cert_2), (43, 1, cert_43), (797, 1, cert_797)]⟩
def cert_68581 : Cert := ⟨68581, 6, [(2, 2, cert_2), (3, 3, cert_3), (5, 1, cert_5), (127, 1, cert_127)]⟩
def cert_68597 : Cert := ⟨68597, 2, [(2, 2, cert_2), (11, 1, cert_11), (1559, 1, cert_1559)]⟩
def cert_68611 : Cert := ⟨68611, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2287, 1, cert_2287)]⟩
def cert_68633 : Cert := ⟨68633, 3, [(2, 3, cert_2), (23, 1, cert_23), (373, 1, cert_373)]⟩
def cert_68639 : Cert := ⟨68639, 7, [(2, 1, cert_2), (34319, 1, cert_34319)]⟩
def cert_68659 : Cert := ⟨68659, 2, [(2, 1, cert_2), (3, 1, cert_3), (11443, 1, cert_11443)]⟩
def cert_68669 : Cert := ⟨68669, 2, [(2, 2, cert_2), (17167, 1, cert_17167)]⟩
def cert_68683 : Cert := ⟨68683, 2, [(2, 1, cert_2), (3, 1, cert_3), (11447, 1, cert_11447)]⟩
def cert_68687 : Cert := ⟨68687, 5, [(2, 1, cert_2), (61, 1, cert_61), (563, 1, cert_563)]⟩
def cert_68699 : Cert := ⟨68699, 2, [(2, 1, cert_2), (7, 2, cert_7), (701, 1, cert_701)]⟩
def cert_68711 : Cert := ⟨68711, 11, [(2, 1, cert_2), (5, 1, cert_5), (6871, 1, cert_6871)]⟩
def cert_68713 : Cert := ⟨68713, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (409, 1, cert_409)]⟩
def cert_68729 : Cert := ⟨68729, 3, [(2, 3, cert_2), (11, 2, cert_11), (71, 1, cert_71)]⟩
def cert_68737 : Cert := ⟨68737, 5, [(2, 7, cert_2), (3, 1, cert_3), (179, 1, cert_179)]⟩
def cert_68743 : Cert := ⟨68743, 3, [(2, 1, cert_2), (3, 3, cert_3), (19, 1, cert_19), (67, 1, cert_67)]⟩
def cert_68767 : Cert := ⟨68767, 3, [(2, 1, cert_2), (3, 1, cert_3), (73, 1, cert_73), (157, 1, cert_157)]⟩
def cert_68771 : Cert := ⟨68771, 10, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (23, 2, cert_23)]⟩
def cert_68777 : Cert := ⟨68777, 3, [(2, 3, cert_2), (8597, 1, cert_8597)]⟩
def cert_68791 : Cert := ⟨68791, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2293, 1, cert_2293)]⟩
def cert_68813 : Cert := ⟨68813, 2, [(2, 2, cert_2), (17203, 1, cert_17203)]⟩
def cert_68819 : Cert := ⟨68819, 2, [(2, 1, cert_2), (19, 1, cert_19), (1811, 1, cert_1811)]⟩
def cert_68821 : Cert := ⟨68821, 14, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (31, 1, cert_31), (37, 1, cert_37)]⟩
def cert_68879 : Cert := ⟨68879, 13, [(2, 1, cert_2), (34439, 1, cert_34439)]⟩
def cert_68891 : Cert := ⟨68891, 2, [(2, 1, cert_2), (5, 1, cert_5), (83, 2, cert_83)]⟩
def cert_68897 : Cert := ⟨68897, 3, [(2, 5, cert_2), (2153, 1, cert_2153)]⟩
def cert_68899 : Cert := ⟨68899, 2, [(2, 1, cert_2), (3, 1, cert_3), (11483, 1, cert_11483)]⟩
def cert_68903 : Cert := ⟨68903, 5, [(2, 1, cert_2), (47, 1, cert_47), (733, 1, cert_733)]⟩
def cert_68909 : Cert := ⟨68909, 2, [(2, 2, cert_2), (7, 1, cert_7), (23, 1, cert_23), (107, 1, cert_107)]⟩
def cert_68917 : Cert := ⟨68917, 5, [(2, 2, cert_2), (3, 1, cert_3), (5743, 1, cert_5743)]⟩
def cert_68947 : Cert := ⟨68947, 2, [(2, 1, cert_2), (3, 1, cert_3), (11491, 1, cert_11491)]⟩
def cert_68963 : Cert := ⟨68963, 2, [(2, 1, cert_2), (29, 2, cert_29), (41, 1, cert_41)]⟩
def cert_69001 : Cert := ⟨69001, 19, [(2, 3, cert_2), (3, 1, cert_3), (5, 3, cert_5), (23, 1, cert_23)]⟩
def cert_69011 : Cert := ⟨69011, 6, [(2, 1, cert_2), (5, 1, cert_5), (67, 1, cert_67), (103, 1, cert_103)]⟩
def cert_69019 : Cert := ⟨69019, 2, [(2, 1, cert_2), (3, 1, cert_3), (11503, 1, cert_11503)]⟩
def cert_69029 : Cert := ⟨69029, 2, [(2, 2, cert_2), (17257, 1, cert_17257)]⟩
def cert_69031 : Cert := ⟨69031, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (13, 1, cert_13), (59, 1, cert_59)]⟩
def cert_69061 : Cert := ⟨69061, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1151, 1, cert_1151)]⟩
def cert_69073 : Cert := ⟨69073, 10, [(2, 4, cert_2), (3, 1, cert_3), (1439, 1, cert_1439)]⟩
def cert_69109 : Cert := ⟨69109, 2, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (443, 1, cert_443)]⟩
def cert_69119 : Cert := ⟨69119, 13, [(2, 1, cert_2), (7, 1, cert_7), (4937, 1, cert_4937)]⟩
def cert_69127 : Cert := ⟨69127, 5, [(2, 1, cert_2), (3, 1, cert_3), (41, 1, cert_41), (281, 1, cert_281)]⟩
def cert_69143 : Cert := ⟨69143, 5, [(2, 1, cert_2), (181, 1, cert_181), (191, 1, cert_191)]⟩
def cert_69149 : Cert := ⟨69149, 2, [(2, 2, cert_2), (59, 1, cert_59), (293, 1, cert_293)]⟩
def cert_69151 : Cert := ⟨69151, 11, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (461, 1, cert_461)]⟩
def cert_69163 : Cert := ⟨69163, 2, [(2, 1, cert_2), (3, 1, cert_3), (11527, 1, cert_11527)]⟩
def cert_69191 : Cert := ⟨69191, 11, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (17, 1, cert_17), (37, 1, cert_37)]⟩
def cert_69193 : Cert := ⟨69193, 10, [(2, 3, cert_2), (3, 2, cert_3), (31, 2, cert_31)]⟩
def cert_69197 : Cert := ⟨69197, 2, [(2, 2, cert_2), (17299, 1, cert_17299)]⟩
def cert_69221 : Cert := ⟨69221, 2, [(2, 2, cert_2), (5, 1, cert_5), (3461, 1, cert_3461)]⟩
def cert_69233 : Cert := ⟨69233, 3, [(2, 4, cert_2), (4327, 1, cert_4327)]⟩
def cert_69239 : Cert := ⟨69239, 7, [(2, 1, cert_2), (13, 1, cert_13), (2663, 1, cert_2663)]⟩
def cert_69247 : Cert := ⟨69247, 3, [(2, 1, cert_2), (3, 2, cert_3), (3847, 1, cert_3847)]⟩
def cert_69257 : Cert := ⟨69257, 3, [(2, 3, cert_2), (11, 1, cert_11), (787, 1, cert_787)]⟩
def cert_69259 : Cert := ⟨69259, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (17, 1, cert_17), (97, 1, cert_97)]⟩
def cert_69263 : Cert := ⟨69263, 5, [(2, 1, cert_2), (34631, 1, cert_34631)]⟩
def cert_69313 : Cert := ⟨69313, 10, [(2, 6, cert_2), (3, 1, cert_3), (19, 2, cert_19)]⟩
def cert_69317 : Cert := ⟨69317, 3, [(2, 2, cert_2), (13, 1, cert_13), (31, 1, cert_31), (43, 1, cert_43)]⟩
def cert_69337 : Cert := ⟨69337, 5, [(2, 3, cert_2), (3, 4, cert_3), (107, 1, cert_107)]⟩
def cert_69341 : Cert := ⟨69341, 3, [(2, 2, cert_2), (5, 1, cert_5), (3467, 1, cert_3467)]⟩
def cert_69371 : Cert := ⟨69371, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (991, 1, cert_991)]⟩
def cert_69379 : Cert := ⟨69379, 2, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (373, 1, cert_373)]⟩
def cert_69383 : Cert := ⟨69383, 5, [(2, 1, cert_2), (113, 1, cert_113), (307, 1, cert_307)]⟩
def cert_69389 : Cert := ⟨69389, 2, [(2, 2, cert_2), (11, 1, cert_11), (19, 1, cert_19), (83, 1, cert_83)]⟩
def cert_69401 : Cert := ⟨69401, 6, [(2, 3, cert_2), (5, 2, cert_5), (347, 1, cert_347)]⟩
def cert_69403 : Cert := ⟨69403, 14, [(2, 1, cert_2), (3, 1, cert_3), (43, 1, cert_43), (269, 1, cert_269)]⟩
def cert_69427 : Cert := ⟨69427, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_69431 : Cert := ⟨69431, 13, [(2, 1, cert_2), (5, 1, cert_5), (53, 1, cert_53), (131, 1, cert_131)]⟩
def cert_69439 : Cert := ⟨69439, 3, [(2, 1, cert_2), (3, 1, cert_3), (71, 1, cert_71), (163, 1, cert_163)]⟩
def cert_69457 : Cert := ⟨69457, 5, [(2, 4, cert_2), (3, 1, cert_3), (1447, 1, cert_1447)]⟩
def cert_69463 : Cert := ⟨69463, 6, [(2, 1, cert_2), (3, 2, cert_3), (17, 1, cert_17), (227, 1, cert_227)]⟩
def cert_69467 : Cert := ⟨69467, 2, [(2, 1, cert_2), (47, 1, cert_47), (739, 1, cert_739)]⟩
def cert_69473 : Cert := ⟨69473, 3, [(2, 5, cert_2), (13, 1, cert_13), (167, 1, cert_167)]⟩
def cert_69481 : Cert := ⟨69481, 7, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (193, 1, cert_193)]⟩
def cert_69491 : Cert := ⟨69491, 2, [(2, 1, cert_2), (5, 1, cert_5), (6949, 1, cert_6949)]⟩
def cert_69497 : Cert := ⟨69497, 3, [(2, 3, cert_2), (7, 1, cert_7), (17, 1, cert_17), (73, 1, cert_73)]⟩
def cert_69499 : Cert := ⟨69499, 3, [(2, 1, cert_2), (3, 5, cert_3), (11, 1, cert_11), (13, 1, cert_13)]⟩
def cert_69539 : Cert := ⟨69539, 2, [(2, 1, cert_2), (7, 1, cert_7), (4967, 1, cert_4967)]⟩
def cert_69557 : Cert := ⟨69557, 2, [(2, 2, cert_2), (17389, 1, cert_17389)]⟩
def cert_69593 : Cert := ⟨69593, 3, [(2, 3, cert_2), (8699, 1, cert_8699)]⟩
def cert_69623 : Cert := ⟨69623, 5, [(2, 1, cert_2), (7, 1, cert_7), (4973, 1, cert_4973)]⟩
def cert_69661 : Cert := ⟨69661, 6, [(2, 2, cert_2), (3, 4, cert_3), (5, 1, cert_5), (43, 1, cert_43)]⟩
def cert_69677 : Cert := ⟨69677, 2, [(2, 2, cert_2), (17419, 1, cert_17419)]⟩
def cert_69691 : Cert := ⟨69691, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (101, 1, cert_101)]⟩
def cert_69697 : Cert := ⟨69697, 5, [(2, 6, cert_2), (3, 2, cert_3), (11, 2, cert_11)]⟩
def cert_69709 : Cert := ⟨69709, 11, [(2, 2, cert_2), (3, 1, cert_3), (37, 1, cert_37), (157, 1, cert_157)]⟩
def cert_69737 : Cert := ⟨69737, 3, [(2, 3, cert_2), (23, 1, cert_23), (379, 1, cert_379)]⟩
def cert_69761 : Cert := ⟨69761, 3, [(2, 7, cert_2), (5, 1, cert_5), (109, 1, cert_109)]⟩
def cert_69763 : Cert := ⟨69763, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (151, 1, cert_151)]⟩
def cert_69767 : Cert := ⟨69767, 5, [(2, 1, cert_2), (34883, 1, cert_34883)]⟩
def cert_69779 : Cert := ⟨69779, 2, [(2, 1, cert_2), (139, 1, cert_139), (251, 1, cert_251)]⟩
def cert_69809 : Cert := ⟨69809, 3, [(2, 4, cert_2), (4363, 1, cert_4363)]⟩
def cert_69821 : Cert := ⟨69821, 7, [(2, 2, cert_2), (5, 1, cert_5), (3491, 1, cert_3491)]⟩
def cert_69829 : Cert := ⟨69829, 10, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (23, 2, cert_23)]⟩
def cert_69833 : Cert := ⟨69833, 5, [(2, 3, cert_2), (7, 1, cert_7), (29, 1, cert_29), (43, 1, cert_43)]⟩
def cert_69847 : Cert := ⟨69847, 10, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1663, 1, cert_1663)]⟩
def cert_69859 : Cert := ⟨69859, 10, [(2, 1, cert_2), (3, 2, cert_3), (3881, 1, cert_3881)]⟩
def cert_69899 : Cert := ⟨69899, 2, [(2, 1, cert_2), (34949, 1, cert_34949)]⟩
def cert_69911 : Cert := ⟨69911, 7, [(2, 1, cert_2), (5, 1, cert_5), (6991, 1, cert_6991)]⟩
def cert_69929 : Cert := ⟨69929, 3, [(2, 3, cert_2), (8741, 1, cert_8741)]⟩
def cert_69931 : Cert := ⟨69931, 3, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (7, 1, cert_7), (37, 1, cert_37)]⟩
def cert_69941 : Cert := ⟨69941, 2, [(2, 2, cert_2), (5, 1, cert_5), (13, 1, cert_13), (269, 1, cert_269)]⟩
def cert_69959 : Cert := ⟨69959, 7, [(2, 1, cert_2), (7, 1, cert_7), (19, 1, cert_19), (263, 1, cert_263)]⟩
def cert_69991 : Cert := ⟨69991, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2333, 1, cert_2333)]⟩
def cert_69997 : Cert := ⟨69997, 2, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (307, 1, cert_307)]⟩
def cert_70001 : Cert := ⟨70001, 3, [(2, 4, cert_2), (5, 4, cert_5), (7, 1, cert_7)]⟩
def cert_70003 : Cert := ⟨70003, 2, [(2, 1, cert_2), (3, 2, cert_3), (3889, 1, cert_3889)]⟩
def cert_70009 : Cert := ⟨70009, 19, [(2, 3, cert_2), (3, 1, cert_3), (2917, 1, cert_2917)]⟩
def cert_70019 : Cert := ⟨70019, 6, [(2, 1, cert_2), (13, 1, cert_13), (2693, 1, cert_2693)]⟩
def cert_70039 : Cert := ⟨70039, 3, [(2, 1, cert_2), (3, 3, cert_3), (1297, 1, cert_1297)]⟩
def cert_70051 : Cert := ⟨70051, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (467, 1, cert_467)]⟩
def cert_70061 : Cert := ⟨70061, 2, [(2, 2, cert_2), (5, 1, cert_5), (31, 1, cert_31), (113, 1, cert_113)]⟩
def cert_70079 : Cert := ⟨70079, 7, [(2, 1, cert_2), (37, 1, cert_37), (947, 1, cert_947)]⟩
def cert_70099 : Cert := ⟨70099, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1669, 1, cert_1669)]⟩
def cert_70121 : Cert := ⟨70121, 6, [(2, 3, cert_2), (5, 1, cert_5), (1753, 1, cert_1753)]⟩
def cert_70123 : Cert := ⟨70123, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (29, 1, cert_29), (31, 1, cert_31)]⟩
def cert_70139 : Cert := ⟨70139, 2, [(2, 1, cert_2), (35069, 1, cert_35069)]⟩
def cert_70141 : Cert := ⟨70141, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (167, 1, cert_167)]⟩
def cert_70157 : Cert := ⟨70157, 2, [(2, 2, cert_2), (17539, 1, cert_17539)]⟩
def cert_70163 : Cert := ⟨70163, 2, [(2, 1, cert_2), (35081, 1, cert_35081)]⟩
def cert_70177 : Cert := ⟨70177, 5, [(2, 5, cert_2), (3, 1, cert_3), (17, 1, cert_17), (43, 1, cert_43)]⟩
def cert_70181 : Cert := ⟨70181, 7, [(2, 2, cert_2), (5, 1, cert_5), (11, 2, cert_11), (29, 1, cert_29)]⟩
def cert_70199 : Cert := ⟨70199, 17, [(2, 1, cert_2), (35099, 1, cert_35099)]⟩
def cert_70201 : Cert := ⟨70201, 14, [(2, 3, cert_2), (3, 3, cert_3), (5, 2, cert_5), (13, 1, cert_13)]⟩
def cert_70207 : Cert := ⟨70207, 5, [(2, 1, cert_2), (3, 1, cert_3), (11701, 1, cert_11701)]⟩
def cert_70223 : Cert := ⟨70223, 5, [(2, 1, cert_2), (35111, 1, cert_35111)]⟩
def cert_70229 : Cert := ⟨70229, 2, [(2, 2, cert_2), (97, 1, cert_97), (181, 1, cert_181)]⟩
def cert_70237 : Cert := ⟨70237, 2, [(2, 2, cert_2), (3, 2, cert_3), (1951, 1, cert_1951)]⟩
def cert_70241 : Cert := ⟨70241, 6, [(2, 5, cert_2), (5, 1, cert_5), (439, 1, cert_439)]⟩
def cert_70249 : Cert := ⟨70249, 23, [(2, 3, cert_2), (3, 1, cert_3), (2927, 1, cert_2927)]⟩
def cert_70271 : Cert := ⟨70271, 11, [(2, 1, cert_2), (5, 1, cert_5), (7027, 1, cert_7027)]⟩
def cert_70289 : Cert := ⟨70289, 3, [(2, 4, cert_2), (23, 1, cert_23), (191, 1, cert_191)]⟩
def cert_70297 : Cert := ⟨70297, 5, [(2, 3, cert_2), (3, 1, cert_3), (29, 1, cert_29), (101, 1, cert_101)]⟩
def cert_70309 : Cert := ⟨70309, 6, [(2, 2, cert_2), (3, 4, cert_3), (7, 1, cert_7), (31, 1, cert_31)]⟩
def cert_70313 : Cert := ⟨70313, 3, [(2, 3, cert_2), (11, 1, cert_11), (17, 1, cert_17), (47, 1, cert_47)]⟩
def cert_70321 : Cert := ⟨70321, 7, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (293, 1, cert_293)]⟩
def cert_70373 : Cert := ⟨70373, 2, [(2, 2, cert_2), (73, 1, cert_73), (241, 1, cert_241)]⟩
def cert_70379 : Cert := ⟨70379, 6, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (457, 1, cert_457)]⟩
def cert_70381 : Cert := ⟨70381, 10, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (17, 1, cert_17), (23, 1, cert_23)]⟩
def cert_70393 : Cert := ⟨70393, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (419, 1, cert_419)]⟩
def cert_70423 : Cert := ⟨70423, 5, [(2, 1, cert_2), (3, 1, cert_3), (11, 2, cert_11), (97, 1, cert_97)]⟩
def cert_70429 : Cert := ⟨70429, 10, [(2, 2, cert_2), (3, 1, cert_3), (5869, 1, cert_5869)]⟩
def cert_70439 : Cert := ⟨70439, 13, [(2, 1, cert_2), (41, 1, cert_41), (859, 1, cert_859)]⟩
def cert_70451 : Cert := ⟨70451, 6, [(2, 1, cert_2), (5, 2, cert_5), (1409, 1, cert_1409)]⟩
def cert_70457 : Cert := ⟨70457, 3, [(2, 3, cert_2), (8807, 1, cert_8807)]⟩
def cert_70459 : Cert := ⟨70459, 3, [(2, 1, cert_2), (3, 1, cert_3), (11743, 1, cert_11743)]⟩
def cert_70481 : Cert := ⟨70481, 3, [(2, 4, cert_2), (5, 1, cert_5), (881, 1, cert_881)]⟩
def cert_70487 : Cert := ⟨70487, 5, [(2, 1, cert_2), (13, 1, cert_13), (2711, 1, cert_2711)]⟩
def cert_70489 : Cert := ⟨70489, 17, [(2, 3, cert_2), (3, 2, cert_3), (11, 1, cert_11), (89, 1, cert_89)]⟩
def cert_70507 : Cert := ⟨70507, 2, [(2, 1, cert_2), (3, 2, cert_3), (3917, 1, cert_3917)]⟩
def cert_70529 : Cert := ⟨70529, 3, [(2, 7, cert_2), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_70549 : Cert := ⟨70549, 2, [(2, 2, cert_2), (3, 1, cert_3), (5879, 1, cert_5879)]⟩
def cert_70571 : Cert := ⟨70571, 2, [(2, 1, cert_2), (5, 1, cert_5), (7057, 1, cert_7057)]⟩
def cert_70573 : Cert := ⟨70573, 2, [(2, 2, cert_2), (3, 1, cert_3), (5881, 1, cert_5881)]⟩
def cert_70583 : Cert := ⟨70583, 5, [(2, 1, cert_2), (35291, 1, cert_35291)]⟩
def cert_70589 : Cert := ⟨70589, 2, [(2, 2, cert_2), (7, 1, cert_7), (2521, 1, cert_2521)]⟩
def cert_70619 : Cert := ⟨70619, 2, [(2, 1, cert_2), (17, 1, cert_17), (31, 1, cert_31), (67, 1, cert_67)]⟩
def cert_70621 : Cert := ⟨70621, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (107, 1, cert_107)]⟩
def cert_70627 : Cert := ⟨70627, 7, [(2, 1, cert_2), (3, 1, cert_3), (79, 1, cert_79), (149, 1, cert_149)]⟩
def cert_70639 : Cert := ⟨70639, 3, [(2, 1, cert_2), (3, 1, cert_3), (61, 1, cert_61), (193, 1, cert_193)]⟩
def cert_70663 : Cert := ⟨70663, 3, [(2, 1, cert_2), (3, 1, cert_3), (11777, 1, cert_11777)]⟩
def cert_70667 : Cert := ⟨70667, 2, [(2, 1, cert_2), (89, 1, cert_89), (397, 1, cert_397)]⟩
def cert_70709 : Cert := ⟨70709, 2, [(2, 2, cert_2), (11, 1, cert_11), (1607, 1, cert_1607)]⟩
def cert_70717 : Cert := ⟨70717, 2, [(2, 2, cert_2), (3, 1, cert_3), (71, 1, cert_71), (83, 1, cert_83)]⟩
def cert_70729 : Cert := ⟨70729, 22, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (421, 1, cert_421)]⟩
def cert_70753 : Cert := ⟨70753, 5, [(2, 5, cert_2), (3, 1, cert_3), (11, 1, cert_11), (67, 1, cert_67)]⟩
def cert_70769 : Cert := ⟨70769, 3, [(2, 4, cert_2), (4423, 1, cert_4423)]⟩
def cert_70783 : Cert := ⟨70783, 3, [(2, 1, cert_2), (3, 1, cert_3), (47, 1, cert_47), (251, 1, cert_251)]⟩
def cert_70793 : Cert := ⟨70793, 3, [(2, 3, cert_2), (8849, 1, cert_8849)]⟩
def cert_70841 : Cert := ⟨70841, 3, [(2, 3, cert_2), (5, 1, cert_5), (7, 1, cert_7), (11, 1, cert_11), (23, 1, cert_23)]⟩
def cert_70843 : Cert := ⟨70843, 2, [(2, 1, cert_2), (3, 1, cert_3), (11807, 1, cert_11807)]⟩
def cert_70849 : Cert := ⟨70849, 17, [(2, 6, cert_2), (3, 3, cert_3), (41, 1, cert_41)]⟩
def cert_70853 : Cert := ⟨70853, 2, [(2, 2, cert_2), (17713, 1, cert_17713)]⟩
def cert_70867 : Cert := ⟨70867, 3, [(2, 1, cert_2), (3, 2, cert_3), (31, 1, cert_31), (127, 1, cert_127)]⟩
def cert_70877 : Cert := ⟨70877, 2, [(2, 2, cert_2), (13, 1, cert_13), (29, 1, cert_29), (47, 1, cert_47)]⟩
def cert_70879 : Cert := ⟨70879, 3, [(2, 1, cert_2), (3, 1, cert_3), (11813, 1, cert_11813)]⟩
def cert_70891 : Cert := ⟨70891, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (139, 1, cert_139)]⟩
def cert_70901 : Cert := ⟨70901, 2, [(2, 2, cert_2), (5, 2, cert_5), (709, 1, cert_709)]⟩
def cert_70919 : Cert := ⟨70919, 7, [(2, 1, cert_2), (59, 1, cert_59), (601, 1, cert_601)]⟩
def cert_70937 : Cert := ⟨70937, 3, [(2, 3, cert_2), (8867, 1, cert_8867)]⟩
def cert_70949 : Cert := ⟨70949, 2, [(2, 2, cert_2), (17737, 1, cert_17737)]⟩
def cert_70951 : Cert := ⟨70951, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (11, 1, cert_11), (43, 1, cert_43)]⟩
def cert_70957 : Cert := ⟨70957, 2, [(2, 2, cert_2), (3, 5, cert_3), (73, 1, cert_73)]⟩
def cert_70969 : Cert := ⟨70969, 11, [(2, 3, cert_2), (3, 1, cert_3), (2957, 1, cert_2957)]⟩
def cert_70979 : Cert := ⟨70979, 2, [(2, 1, cert_2), (23, 1, cert_23), (1543, 1, cert_1543)]⟩
def cert_70981 : Cert := ⟨70981, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (13, 2, cert_13)]⟩
def cert_70991 : Cert := ⟨70991, 7, [(2, 1, cert_2), (5, 1, cert_5), (31, 1, cert_31), (229, 1, cert_229)]⟩
def cert_70999 : Cert := ⟨70999, 11, [(2, 1, cert_2), (3, 1, cert_3), (11833, 1, cert_11833)]⟩
def cert_71023 : Cert := ⟨71023, 6, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 1, cert_19), (89, 1, cert_89)]⟩
def cert_71039 : Cert := ⟨71039, 11, [(2, 1, cert_2), (11, 1, cert_11), (3229, 1, cert_3229)]⟩
def cert_71059 : Cert := ⟨71059, 7, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (911, 1, cert_911)]⟩
def cert_71069 : Cert := ⟨71069, 2, [(2, 2, cert_2), (109, 1, cert_109), (163, 1, cert_163)]⟩
def cert_71089 : Cert := ⟨71089, 11, [(2, 4, cert_2), (3, 1, cert_3), (1481, 1, cert_1481)]⟩
def cert_71119 : Cert := ⟨71119, 3, [(2, 1, cert_2), (3, 4, cert_3), (439, 1, cert_439)]⟩
def cert_71129 : Cert := ⟨71129, 3, [(2, 3, cert_2), (17, 1, cert_17), (523, 1, cert_523)]⟩
def cert_71143 : Cert := ⟨71143, 6, [(2, 1, cert_2), (3, 1, cert_3), (71, 1, cert_71), (167, 1, cert_167)]⟩
def cert_71147 : Cert := ⟨71147, 2, [(2, 1, cert_2), (35573, 1, cert_35573)]⟩
def cert_71153 : Cert := ⟨71153, 3, [(2, 4, cert_2), (4447, 1, cert_4447)]⟩
def cert_71161 : Cert := ⟨71161, 11, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (593, 1, cert_593)]⟩
def cert_71167 : Cert := ⟨71167, 3, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (409, 1, cert_409)]⟩
def cert_71171 : Cert := ⟨71171, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (647, 1, cert_647)]⟩
def cert_71191 : Cert := ⟨71191, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (113, 1, cert_113)]⟩
def cert_71209 : Cert := ⟨71209, 7, [(2, 3, cert_2), (3, 2, cert_3), (23, 1, cert_23), (43, 1, cert_43)]⟩
def cert_71233 : Cert := ⟨71233, 11, [(2, 6, cert_2), (3, 1, cert_3), (7, 1, cert_7), (53, 1, cert_53)]⟩
def cert_71237 : Cert := ⟨71237, 2, [(2, 2, cert_2), (11, 1, cert_11), (1619, 1, cert_1619)]⟩
def cert_71249 : Cert := ⟨71249, 3, [(2, 4, cert_2), (61, 1, cert_61), (73, 1, cert_73)]⟩
def cert_71257 : Cert := ⟨71257, 5, [(2, 3, cert_2), (3, 1, cert_3), (2969, 1, cert_2969)]⟩
def cert_71261 : Cert := ⟨71261, 3, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (509, 1, cert_509)]⟩
def cert_71263 : Cert := ⟨71263, 5, [(2, 1, cert_2), (3, 2, cert_3), (37, 1, cert_37), (107, 1, cert_107)]⟩
def cert_71287 : Cert := ⟨71287, 3, [(2, 1, cert_2), (3, 1, cert_3), (109, 2, cert_109)]⟩
def cert_71317 : Cert := ⟨71317, 2, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (283, 1, cert_283)]⟩
def cert_71327 : Cert := ⟨71327, 5, [(2, 1, cert_2), (19, 1, cert_19), (1877, 1, cert_1877)]⟩
def cert_71329 : Cert := ⟨71329, 7, [(2, 5, cert_2), (3, 1, cert_3), (743, 1, cert_743)]⟩
def cert_71333 : Cert := ⟨71333, 2, [(2, 2, cert_2), (17, 1, cert_17), (1049, 1, cert_1049)]⟩
def cert_71339 : Cert := ⟨71339, 2, [(2, 1, cert_2), (53, 1, cert_53), (673, 1, cert_673)]⟩
def cert_71341 : Cert := ⟨71341, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (29, 1, cert_29), (41, 1, cert_41)]⟩
def cert_71347 : Cert := ⟨71347, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (23, 1, cert_23), (47, 1, cert_47)]⟩
def cert_71353 : Cert := ⟨71353, 5, [(2, 3, cert_2), (3, 2, cert_3), (991, 1, cert_991)]⟩
def cert_71359 : Cert := ⟨71359, 6, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1699, 1, cert_1699)]⟩
def cert_71363 : Cert := ⟨71363, 2, [(2, 1, cert_2), (31, 1, cert_31), (1151, 1, cert_1151)]⟩
def cert_71387 : Cert := ⟨71387, 2, [(2, 1, cert_2), (7, 1, cert_7), (5099, 1, cert_5099)]⟩
def cert_71389 : Cert := ⟨71389, 11, [(2, 2, cert_2), (3, 3, cert_3), (661, 1, cert_661)]⟩
def cert_71399 : Cert := ⟨71399, 11, [(2, 1, cert_2), (29, 1, cert_29), (1231, 1, cert_1231)]⟩
def cert_71411 : Cert := ⟨71411, 2, [(2, 1, cert_2), (5, 1, cert_5), (37, 1, cert_37), (193, 1, cert_193)]⟩
def cert_71419 : Cert := ⟨71419, 2, [(2, 1, cert_2), (3, 1, cert_3), (11903, 1, cert_11903)]⟩
def cert_71453 : Cert := ⟨71453, 2, [(2, 2, cert_2), (17863, 1, cert_17863)]⟩
def cert_71471 : Cert := ⟨71471, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1021, 1, cert_1021)]⟩
def cert_71479 : Cert := ⟨71479, 6, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (19, 2, cert_19)]⟩
def cert_71483 : Cert := ⟨71483, 2, [(2, 1, cert_2), (103, 1, cert_103), (347, 1, cert_347)]⟩
def cert_71503 : Cert := ⟨71503, 3, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (701, 1, cert_701)]⟩
def cert_71537 : Cert := ⟨71537, 3, [(2, 4, cert_2), (17, 1, cert_17), (263, 1, cert_263)]⟩
def cert_71549 : Cert := ⟨71549, 2, [(2, 2, cert_2), (31, 1, cert_31), (577, 1, cert_577)]⟩
def cert_71551 : Cert := ⟨71551, 6, [(2, 1, cert_2), (3, 3, cert_3), (5, 2, cert_5), (53, 1, cert_53)]⟩
def cert_71569 : Cert := ⟨71569, 19, [(2, 4, cert_2), (3, 2, cert_3), (7, 1, cert_7), (71, 1, cert_71)]⟩
def cert_71593 : Cert := ⟨71593, 5, [(2, 3, cert_2), (3, 1, cert_3), (19, 1, cert_19), (157, 1, cert_157)]⟩
def cert_71597 : Cert := ⟨71597, 2, [(2, 2, cert_2), (7, 1, cert_7), (2557, 1, cert_2557)]⟩
def cert_71633 : Cert := ⟨71633, 3, [(2, 4, cert_2), (11, 2, cert_11), (37, 1, cert_37)]⟩
def cert_71647 : Cert := ⟨71647, 3, [(2, 1, cert_2), (3, 1, cert_3), (11941, 1, cert_11941)]⟩
def cert_71663 : Cert := ⟨71663, 5, [(2, 1, cert_2), (35831, 1, cert_35831)]⟩
def cert_71671 : Cert := ⟨71671, 15, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2389, 1, cert_2389)]⟩
def cert_71693 : Cert := ⟨71693, 2, [(2, 2, cert_2), (17923, 1, cert_17923)]⟩
def cert_71707 : Cert := ⟨71707, 2, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (19, 1, cert_19), (37, 1, cert_37)]⟩
def cert_71711 : Cert := ⟨71711, 17, [(2, 1, cert_2), (5, 1, cert_5), (71, 1, cert_71), (101, 1, cert_101)]⟩
def cert_71713 : Cert := ⟨71713, 5, [(2, 5, cert_2), (3, 3, cert_3), (83, 1, cert_83)]⟩
def cert_71741 : Cert := ⟨71741, 2, [(2, 2, cert_2), (5, 1, cert_5), (17, 1, cert_17), (211, 1, cert_211)]⟩
def cert_71761 : Cert := ⟨71761, 44, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (23, 1, cert_23)]⟩
def cert_71777 : Cert := ⟨71777, 3, [(2, 5, cert_2), (2243, 1, cert_2243)]⟩
def cert_71789 : Cert := ⟨71789, 2, [(2, 2, cert_2), (131, 1, cert_131), (137, 1, cert_137)]⟩
def cert_71807 : Cert := ⟨71807, 5, [(2, 1, cert_2), (7, 1, cert_7), (23, 1, cert_23), (223, 1, cert_223)]⟩
def cert_71809 : Cert := ⟨71809, 7, [(2, 7, cert_2), (3, 1, cert_3), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_71821 : Cert := ⟨71821, 2, [(2, 2, cert_2), (3, 3, cert_3), (5, 1, cert_5), (7, 1, cert_7), (19, 1, cert_19)]⟩
def cert_71837 : Cert := ⟨71837, 2, [(2, 2, cert_2), (17959, 1, cert_17959)]⟩
def cert_71843 : Cert := ⟨71843, 2, [(2, 1, cert_2), (17, 1, cert_17), (2113, 1, cert_2113)]⟩
def cert_71849 : Cert := ⟨71849, 3, [(2, 3, cert_2), (7, 1, cert_7), (1283, 1, cert_1283)]⟩
def cert_71861 : Cert := ⟨71861, 7, [(2, 2, cert_2), (5, 1, cert_5), (3593, 1, cert_3593)]⟩
def cert_71867 : Cert := ⟨71867, 2, [(2, 1, cert_2), (35933, 1, cert_35933)]⟩
def cert_71879 : Cert := ⟨71879, 11, [(2, 1, cert_2), (83, 1, cert_83), (433, 1, cert_433)]⟩
def cert_71881 : Cert := ⟨71881, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (599, 1, cert_599)]⟩
def cert_71887 : Cert := ⟨71887, 3, [(2, 1, cert_2), (3, 1, cert_3), (11981, 1, cert_11981)]⟩
def cert_71899 : Cert := ⟨71899, 2, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (521, 1, cert_521)]⟩
def cert_71909 : Cert := ⟨71909, 2, [(2, 2, cert_2), (17977, 1, cert_17977)]⟩
def cert_71917 : Cert := ⟨71917, 2, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (461, 1, cert_461)]⟩
def cert_71933 : Cert := ⟨71933, 2, [(2, 2, cert_2), (7, 2, cert_7), (367, 1, cert_367)]⟩
def cert_71941 : Cert := ⟨71941, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (109, 1, cert_109)]⟩
def cert_71947 : Cert := ⟨71947, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (571, 1, cert_571)]⟩
def cert_71971 : Cert := ⟨71971, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2399, 1, cert_2399)]⟩
def cert_71983 : Cert := ⟨71983, 3, [(2, 1, cert_2), (3, 3, cert_3), (31, 1, cert_31), (43, 1, cert_43)]⟩
def cert_71987 : Cert := ⟨71987, 2, [(2, 1, cert_2), (35993, 1, cert_35993)]⟩
def cert_71993 : Cert := ⟨71993, 3, [(2, 3, cert_2), (8999, 1, cert_8999)]⟩
def cert_71999 : Cert := ⟨71999, 7, [(2, 1, cert_2), (35999, 1, cert_35999)]⟩
def cert_72019 : Cert := ⟨72019, 2, [(2, 1, cert_2), (3, 2, cert_3), (4001, 1, cert_4001)]⟩
def cert_72047 : Cert := ⟨72047, 5, [(2, 1, cert_2), (13, 1, cert_13), (17, 1, cert_17), (163, 1, cert_163)]⟩
def cert_72053 : Cert := ⟨72053, 2, [(2, 2, cert_2), (18013, 1, cert_18013)]⟩
def cert_72073 : Cert := ⟨72073, 5, [(2, 3, cert_2), (3, 2, cert_3), (7, 1, cert_7), (11, 1, cert_11), (13, 1, cert_13)]⟩
def cert_72089 : Cert := ⟨72089, 3, [(2, 3, cert_2), (9011, 1, cert_9011)]⟩
def cert_72101 : Cert := ⟨72101, 2, [(2, 2, cert_2), (5, 2, cert_5), (7, 1, cert_7), (103, 1, cert_103)]⟩
def cert_72103 : Cert := ⟨72103, 6, [(2, 1, cert_2), (3, 1, cert_3), (61, 1, cert_61), (197, 1, cert_197)]⟩
def cert_72109 : Cert := ⟨72109, 2, [(2, 2, cert_2), (3, 2, cert_3), (2003, 1, cert_2003)]⟩
def cert_72161 : Cert := ⟨72161, 6, [(2, 5, cert_2), (5, 1, cert_5), (11, 1, cert_11), (41, 1, cert_41)]⟩
def cert_72167 : Cert := ⟨72167, 5, [(2, 1, cert_2), (36083, 1, cert_36083)]⟩
def cert_72169 : Cert := ⟨72169, 7, [(2, 3, cert_2), (3, 1, cert_3), (31, 1, cert_31), (97, 1, cert_97)]⟩
def cert_72211 : Cert := ⟨72211, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (29, 1, cert_29), (83, 1, cert_83)]⟩
def cert_72221 : Cert := ⟨72221, 2, [(2, 2, cert_2), (5, 1, cert_5), (23, 1, cert_23), (157, 1, cert_157)]⟩
def cert_72223 : Cert := ⟨72223, 3, [(2, 1, cert_2), (3, 1, cert_3), (12037, 1, cert_12037)]⟩
def cert_72227 : Cert := ⟨72227, 2, [(2, 1, cert_2), (7, 2, cert_7), (11, 1, cert_11), (67, 1, cert_67)]⟩
def cert_72229 : Cert := ⟨72229, 2, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (463, 1, cert_463)]⟩
def cert_72251 : Cert := ⟨72251, 7, [(2, 1, cert_2), (5, 3, cert_5), (17, 2, cert_17)]⟩
def cert_72269 : Cert := ⟨72269, 3, [(2, 2, cert_2), (7, 1, cert_7), (29, 1, cert_29), (89, 1, cert_89)]⟩
def cert_72271 : Cert := ⟨72271, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (11, 1, cert_11), (73, 1, cert_73)]⟩
def cert_72277 : Cert := ⟨72277, 5, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (317, 1, cert_317)]⟩
def cert_72287 : Cert := ⟨72287, 5, [(2, 1, cert_2), (47, 1, cert_47), (769, 1, cert_769)]⟩
def cert_72307 : Cert := ⟨72307, 3, [(2, 1, cert_2), (3, 3, cert_3), (13, 1, cert_13), (103, 1, cert_103)]⟩
def cert_72313 : Cert := ⟨72313, 5, [(2, 3, cert_2), (3, 1, cert_3), (23, 1, cert_23), (131, 1, cert_131)]⟩
def cert_72337 : Cert := ⟨72337, 7, [(2, 4, cert_2), (3, 1, cert_3), (11, 1, cert_11), (137, 1, cert_137)]⟩
def cert_72341 : Cert := ⟨72341, 2, [(2, 2, cert_2), (5, 1, cert_5), (3617, 1, cert_3617)]⟩
def cert_72353 : Cert := ⟨72353, 3, [(2, 5, cert_2), (7, 1, cert_7), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_72367 : Cert := ⟨72367, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1723, 1, cert_1723)]⟩
def cert_72379 : Cert := ⟨72379, 2, [(2, 1, cert_2), (3, 2, cert_3), (4021, 1, cert_4021)]⟩
def cert_72383 : Cert := ⟨72383, 5, [(2, 1, cert_2), (36191, 1, cert_36191)]⟩
def cert_72421 : Cert := ⟨72421, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (71, 1, cert_71)]⟩
def cert_72431 : Cert := ⟨72431, 13, [(2, 1, cert_2), (5, 1, cert_5), (7243, 1, cert_7243)]⟩
def cert_72467 : Cert := ⟨72467, 2, [(2, 1, cert_2), (19, 1, cert_19), (1907, 1, cert_1907)]⟩
def cert_72469 : Cert := ⟨72469, 6, [(2, 2, cert_2), (3, 3, cert_3), (11, 1, cert_11), (61, 1, cert_61)]⟩
def cert_72481 : Cert := ⟨72481, 11, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (151, 1, cert_151)]⟩
def cert_72493 : Cert := ⟨72493, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (863, 1, cert_863)]⟩
def cert_72497 : Cert := ⟨72497, 5, [(2, 4, cert_2), (23, 1, cert_23), (197, 1, cert_197)]⟩
def cert_72503 : Cert := ⟨72503, 5, [(2, 1, cert_2), (36251, 1, cert_36251)]⟩
def cert_72533 : Cert := ⟨72533, 2, [(2, 2, cert_2), (18133, 1, cert_18133)]⟩
def cert_72547 : Cert := ⟨72547, 2, [(2, 1, cert_2), (3, 1, cert_3), (107, 1, cert_107), (113, 1, cert_113)]⟩
def cert_72551 : Cert := ⟨72551, 13, [(2, 1, cert_2), (5, 2, cert_5), (1451, 1, cert_1451)]⟩
def cert_72559 : Cert := ⟨72559, 3, [(2, 1, cert_2), (3, 2, cert_3), (29, 1, cert_29), (139, 1, cert_139)]⟩
def cert_72577 : Cert := ⟨72577, 5, [(2, 7, cert_2), (3, 4, cert_3), (7, 1, cert_7)]⟩
def cert_72613 : Cert := ⟨72613, 2, [(2, 2, cert_2), (3, 2, cert_3), (2017, 1, cert_2017)]⟩
def cert_72617 : Cert := ⟨72617, 3, [(2, 3, cert_2), (29, 1, cert_29), (313, 1, cert_313)]⟩
def cert_72623 : Cert := ⟨72623, 5, [(2, 1, cert_2), (11, 1, cert_11), (3301, 1, cert_3301)]⟩
def cert_72643 : Cert := ⟨72643, 2, [(2, 1, cert_2), (3, 1, cert_3), (12107, 1, cert_12107)]⟩
def cert_72647 : Cert := ⟨72647, 5, [(2, 1, cert_2), (7, 1, cert_7), (5189, 1, cert_5189)]⟩
def cert_72649 : Cert := ⟨72649, 7, [(2, 3, cert_2), (3, 2, cert_3), (1009, 1, cert_1009)]⟩
def cert_72671 : Cert := ⟨72671, 7, [(2, 1, cert_2), (5, 1, cert_5), (13, 2, cert_13), (43, 1, cert_43)]⟩
def cert_72673 : Cert := ⟨72673, 5, [(2, 5, cert_2), (3, 1, cert_3), (757, 1, cert_757)]⟩
def cert_72679 : Cert := ⟨72679, 6, [(2, 1, cert_2), (3, 1, cert_3), (12113, 1, cert_12113)]⟩
def cert_72689 : Cert := ⟨72689, 3, [(2, 4, cert_2), (7, 1, cert_7), (11, 1, cert_11), (59, 1, cert_59)]⟩
def cert_72701 : Cert := ⟨72701, 2, [(2, 2, cert_2), (5, 2, cert_5), (727, 1, cert_727)]⟩
def cert_72707 : Cert := ⟨72707, 2, [(2, 1, cert_2), (36353, 1, cert_36353)]⟩
def cert_72719 : Cert := ⟨72719, 11, [(2, 1, cert_2), (103, 1, cert_103), (353, 1, cert_353)]⟩
def cert_72727 : Cert := ⟨72727, 7, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (23, 1, cert_23), (31, 1, cert_31)]⟩
def cert_72733 : Cert := ⟨72733, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_72763 : Cert := ⟨72763, 2, [(2, 1, cert_2), (3, 1, cert_3), (67, 1, cert_67), (181, 1, cert_181)]⟩
def cert_72767 : Cert := ⟨72767, 5, [(2, 1, cert_2), (36383, 1, cert_36383)]⟩
def cert_72797 : Cert := ⟨72797, 2, [(2, 2, cert_2), (18199, 1, cert_18199)]⟩
def cert_72817 : Cert := ⟨72817, 5, [(2, 4, cert_2), (3, 1, cert_3), (37, 1, cert_37), (41, 1, cert_41)]⟩
def cert_72823 : Cert := ⟨72823, 5, [(2, 1, cert_2), (3, 1, cert_3), (53, 1, cert_53), (229, 1, cert_229)]⟩
def cert_72859 : Cert := ⟨72859, 2, [(2, 1, cert_2), (3, 1, cert_3), (12143, 1, cert_12143)]⟩
def cert_72871 : Cert := ⟨72871, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (347, 1, cert_347)]⟩
def cert_72883 : Cert := ⟨72883, 3, [(2, 1, cert_2), (3, 2, cert_3), (4049, 1, cert_4049)]⟩
def cert_72889 : Cert := ⟨72889, 7, [(2, 3, cert_2), (3, 1, cert_3), (3037, 1, cert_3037)]⟩
def cert_72893 : Cert := ⟨72893, 2, [(2, 2, cert_2), (18223, 1, cert_18223)]⟩
def cert_72901 : Cert := ⟨72901, 2, [(2, 2, cert_2), (3, 6, cert_3), (5, 2, cert_5)]⟩
def cert_72907 : Cert := ⟨72907, 2, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (419, 1, cert_419)]⟩
def cert_72911 : Cert := ⟨72911, 11, [(2, 1, cert_2), (5, 1, cert_5), (23, 1, cert_23), (317, 1, cert_317)]⟩
def cert_72931 : Cert := ⟨72931, 10, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_72937 : Cert := ⟨72937, 5, [(2, 3, cert_2), (3, 2, cert_3), (1013, 1, cert_1013)]⟩
def cert_72949 : Cert := ⟨72949, 2, [(2, 2, cert_2), (3, 1, cert_3), (6079, 1, cert_6079)]⟩
def cert_72953 : Cert := ⟨72953, 3, [(2, 3, cert_2), (11, 1, cert_11), (829, 1, cert_829)]⟩
def cert_72959 : Cert := ⟨72959, 17, [(2, 1, cert_2), (36479, 1, cert_36479)]⟩
def cert_72973 : Cert := ⟨72973, 2, [(2, 2, cert_2), (3, 2, cert_3), (2027, 1, cert_2027)]⟩
def cert_72997 : Cert := ⟨72997, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (79, 1, cert_79)]⟩
def cert_73013 : Cert := ⟨73013, 2, [(2, 2, cert_2), (18253, 1, cert_18253)]⟩
def cert_73019 : Cert := ⟨73019, 2, [(2, 1, cert_2), (11, 1, cert_11), (3319, 1, cert_3319)]⟩
def cert_73037 : Cert := ⟨73037, 2, [(2, 2, cert_2), (19, 1, cert_19), (31, 2, cert_31)]⟩
def cert_73039 : Cert := ⟨73039, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (37, 1, cert_37), (47, 1, cert_47)]⟩
def cert_73043 : Cert := ⟨73043, 2, [(2, 1, cert_2), (59, 1, cert_59), (619, 1, cert_619)]⟩
def cert_73061 : Cert := ⟨73061, 2, [(2, 2, cert_2), (5, 1, cert_5), (13, 1, cert_13), (281, 1, cert_281)]⟩
def cert_73063 : Cert := ⟨73063, 3, [(2, 1, cert_2), (3, 4, cert_3), (11, 1, cert_11), (41, 1, cert_41)]⟩
def cert_73079 : Cert := ⟨73079, 13, [(2, 1, cert_2), (61, 1, cert_61), (599, 1, cert_599)]⟩
def cert_73127 : Cert := ⟨73127, 5, [(2, 1, cert_2), (36563, 1, cert_36563)]⟩
def cert_73133 : Cert := ⟨73133, 2, [(2, 2, cert_2), (47, 1, cert_47), (389, 1, cert_389)]⟩
def cert_73141 : Cert := ⟨73141, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (53, 1, cert_53)]⟩
def cert_73243 : Cert := ⟨73243, 3, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (313, 1, cert_313)]⟩
def cert_73259 : Cert := ⟨73259, 2, [(2, 1, cert_2), (36629, 1, cert_36629)]⟩
def cert_73291 : Cert := ⟨73291, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (349, 1, cert_349)]⟩
def cert_73303 : Cert := ⟨73303, 5, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (643, 1, cert_643)]⟩
def cert_73309 : Cert := ⟨73309, 2, [(2, 2, cert_2), (3, 1, cert_3), (41, 1, cert_41), (149, 1, cert_149)]⟩
def cert_73327 : Cert := ⟨73327, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 2, cert_11), (101, 1, cert_101)]⟩
def cert_73331 : Cert := ⟨73331, 2, [(2, 1, cert_2), (5, 1, cert_5), (7333, 1, cert_7333)]⟩
def cert_73351 : Cert := ⟨73351, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 2, cert_5), (163, 1, cert_163)]⟩
def cert_73361 : Cert := ⟨73361, 11, [(2, 4, cert_2), (5, 1, cert_5), (7, 1, cert_7), (131, 1, cert_131)]⟩
def cert_73363 : Cert := ⟨73363, 5, [(2, 1, cert_2), (3, 1, cert_3), (12227, 1, cert_12227)]⟩
def cert_73369 : Cert := ⟨73369, 11, [(2, 3, cert_2), (3, 2, cert_3), (1019, 1, cert_1019)]⟩
def cert_73387 : Cert := ⟨73387, 2, [(2, 1, cert_2), (3, 5, cert_3), (151, 1, cert_151)]⟩
def cert_73421 : Cert := ⟨73421, 2, [(2, 2, cert_2), (5, 1, cert_5), (3671, 1, cert_3671)]⟩
def cert_73433 : Cert := ⟨73433, 3, [(2, 3, cert_2), (67, 1, cert_67), (137, 1, cert_137)]⟩
def cert_73453 : Cert := ⟨73453, 2, [(2, 2, cert_2), (3, 1, cert_3), (6121, 1, cert_6121)]⟩
def cert_73459 : Cert := ⟨73459, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (11, 1, cert_11), (53, 1, cert_53)]⟩
def cert_73471 : Cert := ⟨73471, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (31, 1, cert_31), (79, 1, cert_79)]⟩
def cert_73477 : Cert := ⟨73477, 6, [(2, 2, cert_2), (3, 2, cert_3), (13, 1, cert_13), (157, 1, cert_157)]⟩
def cert_73483 : Cert := ⟨73483, 2, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (331, 1, cert_331)]⟩
def cert_73523 : Cert := ⟨73523, 2, [(2, 1, cert_2), (36761, 1, cert_36761)]⟩
def cert_73529 : Cert := ⟨73529, 3, [(2, 3, cert_2), (7, 1, cert_7), (13, 1, cert_13), (101, 1, cert_101)]⟩
def cert_73553 : Cert := ⟨73553, 3, [(2, 4, cert_2), (4597, 1, cert_4597)]⟩
def cert_73561 : Cert := ⟨73561, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (613, 1, cert_613)]⟩
def cert_73571 : Cert := ⟨73571, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1051, 1, cert_1051)]⟩
def cert_73583 : Cert := ⟨73583, 5, [(2, 1, cert_2), (36791, 1, cert_36791)]⟩
def cert_73589 : Cert := ⟨73589, 2, [(2, 2, cert_2), (18397, 1, cert_18397)]⟩
def cert_73597 : Cert := ⟨73597, 2, [(2, 2, cert_2), (3, 1, cert_3), (6133, 1, cert_6133)]⟩
def cert_73609 : Cert := ⟨73609, 19, [(2, 3, cert_2), (3, 1, cert_3), (3067, 1, cert_3067)]⟩
def cert_73613 : Cert := ⟨73613, 2, [(2, 2, cert_2), (7, 1, cert_7), (11, 1, cert_11), (239, 1, cert_239)]⟩
def cert_73643 : Cert := ⟨73643, 2, [(2, 1, cert_2), (36821, 1, cert_36821)]⟩
def cert_73651 : Cert := ⟨73651, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (491, 1, cert_491)]⟩
def cert_73673 : Cert := ⟨73673, 3, [(2, 3, cert_2), (9209, 1, cert_9209)]⟩
def cert_73679 : Cert := ⟨73679, 14, [(2, 1, cert_2), (11, 1, cert_11), (17, 1, cert_17), (197, 1, cert_197)]⟩
def cert_73681 : Cert := ⟨73681, 14, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (307, 1, cert_307)]⟩
def cert_73693 : Cert := ⟨73693, 2, [(2, 2, cert_2), (3, 2, cert_3), (23, 1, cert_23), (89, 1, cert_89)]⟩
def cert_73709 : Cert := ⟨73709, 2, [(2, 2, cert_2), (18427, 1, cert_18427)]⟩
def cert_73721 : Cert := ⟨73721, 6, [(2, 3, cert_2), (5, 1, cert_5), (19, 1, cert_19), (97, 1, cert_97)]⟩
def cert_73727 : Cert := ⟨73727, 5, [(2, 1, cert_2), (191, 1, cert_191), (193, 1, cert_193)]⟩
def cert_73751 : Cert := ⟨73751, 13, [(2, 1, cert_2), (5, 4, cert_5), (59, 1, cert_59)]⟩
def cert_73771 : Cert := ⟨73771, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2459, 1, cert_2459)]⟩
def cert_73783 : Cert := ⟨73783, 3, [(2, 1, cert_2), (3, 2, cert_3), (4099, 1, cert_4099)]⟩
def cert_73819 : Cert := ⟨73819, 3, [(2, 1, cert_2), (3, 3, cert_3), (1367, 1, cert_1367)]⟩
def cert_73847 : Cert := ⟨73847, 5, [(2, 1, cert_2), (36923, 1, cert_36923)]⟩
def cert_73849 : Cert := ⟨73849, 7, [(2, 3, cert_2), (3, 1, cert_3), (17, 1, cert_17), (181, 1, cert_181)]⟩
def cert_73859 : Cert := ⟨73859, 2, [(2, 1, cert_2), (36929, 1, cert_36929)]⟩
def cert_73867 : Cert := ⟨73867, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (947, 1, cert_947)]⟩
def cert_73877 : Cert := ⟨73877, 2, [(2, 2, cert_2), (11, 1, cert_11), (23, 1, cert_23), (73, 1, cert_73)]⟩
def cert_73897 : Cert := ⟨73897, 5, [(2, 3, cert_2), (3, 1, cert_3), (3079, 1, cert_3079)]⟩
def cert_73939 : Cert := ⟨73939, 2, [(2, 1, cert_2), (3, 1, cert_3), (12323, 1, cert_12323)]⟩
def cert_73943 : Cert := ⟨73943, 5, [(2, 1, cert_2), (11, 1, cert_11), (3361, 1, cert_3361)]⟩
def cert_73951 : Cert := ⟨73951, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (17, 1, cert_17), (29, 1, cert_29)]⟩
def cert_73961 : Cert := ⟨73961, 3, [(2, 3, cert_2), (5, 1, cert_5), (43, 2, cert_43)]⟩
def cert_73973 : Cert := ⟨73973, 2, [(2, 2, cert_2), (18493, 1, cert_18493)]⟩
def cert_73999 : Cert := ⟨73999, 6, [(2, 1, cert_2), (3, 2, cert_3), (4111, 1, cert_4111)]⟩
def cert_74017 : Cert := ⟨74017, 7, [(2, 5, cert_2), (3, 2, cert_3), (257, 1, cert_257)]⟩
def cert_74021 : Cert := ⟨74021, 2, [(2, 2, cert_2), (5, 1, cert_5), (3701, 1, cert_3701)]⟩
def cert_74027 : Cert := ⟨74027, 2, [(2, 1, cert_2), (37013, 1, cert_37013)]⟩
def cert_74047 : Cert := ⟨74047, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (41, 1, cert_41), (43, 1, cert_43)]⟩
def cert_74051 : Cert := ⟨74051, 6, [(2, 1, cert_2), (5, 2, cert_5), (1481, 1, cert_1481)]⟩
def cert_74077 : Cert := ⟨74077, 5, [(2, 2, cert_2), (3, 1, cert_3), (6173, 1, cert_6173)]⟩
def cert_74093 : Cert := ⟨74093, 2, [(2, 2, cert_2), (18523, 1, cert_18523)]⟩
def cert_74099 : Cert := ⟨74099, 2, [(2, 1, cert_2), (37049, 1, cert_37049)]⟩
def cert_74101 : Cert := ⟨74101, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_74131 : Cert := ⟨74131, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (353, 1, cert_353)]⟩
def cert_74143 : Cert := ⟨74143, 5, [(2, 1, cert_2), (3, 3, cert_3), (1373, 1, cert_1373)]⟩
def cert_74149 : Cert := ⟨74149, 2, [(2, 2, cert_2), (3, 1, cert_3), (37, 1, cert_37), (167, 1, cert_167)]⟩
def cert_74159 : Cert := ⟨74159, 13, [(2, 1, cert_2), (7, 1, cert_7), (5297, 1, cert_5297)]⟩
def cert_74161 : Cert := ⟨74161, 7, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (103, 1, cert_103)]⟩
def cert_74167 : Cert := ⟨74167, 5, [(2, 1, cert_2), (3, 1, cert_3), (47, 1, cert_47), (263, 1, cert_263)]⟩
def cert_74177 : Cert := ⟨74177, 3, [(2, 6, cert_2), (19, 1, cert_19), (61, 1, cert_61)]⟩
def cert_74189 : Cert := ⟨74189, 2, [(2, 2, cert_2), (17, 1, cert_17), (1091, 1, cert_1091)]⟩
def cert_74197 : Cert := ⟨74197, 5, [(2, 2, cert_2), (3, 4, cert_3), (229, 1, cert_229)]⟩
def cert_74201 : Cert := ⟨74201, 6, [(2, 3, cert_2), (5, 2, cert_5), (7, 1, cert_7), (53, 1, cert_53)]⟩
def cert_74203 : Cert := ⟨74203, 2, [(2, 1, cert_2), (3, 1, cert_3), (83, 1, cert_83), (149, 1, cert_149)]⟩
def cert_74209 : Cert := ⟨74209, 19, [(2, 5, cert_2), (3, 1, cert_3), (773, 1, cert_773)]⟩
def cert_74219 : Cert := ⟨74219, 2, [(2, 1, cert_2), (43, 1, cert_43), (863, 1, cert_863)]⟩
def cert_74231 : Cert := ⟨74231, 11, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (571, 1, cert_571)]⟩
def cert_74257 : Cert := ⟨74257, 5, [(2, 4, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_74279 : Cert := ⟨74279, 7, [(2, 1, cert_2), (37139, 1, cert_37139)]⟩
def cert_74287 : Cert := ⟨74287, 3, [(2, 1, cert_2), (3, 2, cert_3), (4127, 1, cert_4127)]⟩
def cert_74293 : Cert := ⟨74293, 5, [(2, 2, cert_2), (3, 1, cert_3), (41, 1, cert_41), (151, 1, cert_151)]⟩
def cert_74297 : Cert := ⟨74297, 3, [(2, 3, cert_2), (37, 1, cert_37), (251, 1, cert_251)]⟩
def cert_74311 : Cert := ⟨74311, 12, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2477, 1, cert_2477)]⟩
def cert_74317 : Cert := ⟨74317, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (563, 1, cert_563)]⟩
def cert_74353 : Cert := ⟨74353, 5, [(2, 4, cert_2), (3, 1, cert_3), (1549, 1, cert_1549)]⟩
def cert_74357 : Cert := ⟨74357, 2, [(2, 2, cert_2), (29, 1, cert_29), (641, 1, cert_641)]⟩
def cert_74363 : Cert := ⟨74363, 2, [(2, 1, cert_2), (37181, 1, cert_37181)]⟩
def cert_74377 : Cert := ⟨74377, 5, [(2, 3, cert_2), (3, 2, cert_3), (1033, 1, cert_1033)]⟩
def cert_74381 : Cert := ⟨74381, 2, [(2, 2, cert_2), (5, 1, cert_5), (3719, 1, cert_3719)]⟩
def cert_74383 : Cert := ⟨74383, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (11, 1, cert_11), (23, 1, cert_23)]⟩
def cert_74411 : Cert := ⟨74411, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1063, 1, cert_1063)]⟩
def cert_74413 : Cert := ⟨74413, 5, [(2, 2, cert_2), (3, 3, cert_3), (13, 1, cert_13), (53, 1, cert_53)]⟩
def cert_74419 : Cert := ⟨74419, 2, [(2, 1, cert_2), (3, 1, cert_3), (79, 1, cert_79), (157, 1, cert_157)]⟩
def cert_74441 : Cert := ⟨74441, 3, [(2, 3, cert_2), (5, 1, cert_5), (1861, 1, cert_1861)]⟩
def cert_74449 : Cert := ⟨74449, 13, [(2, 4, cert_2), (3, 2, cert_3), (11, 1, cert_11), (47, 1, cert_47)]⟩
def cert_74453 : Cert := ⟨74453, 2, [(2, 2, cert_2), (7, 1, cert_7), (2659, 1, cert_2659)]⟩
def cert_74471 : Cert := ⟨74471, 11, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (677, 1, cert_677)]⟩
def cert_74507 : Cert := ⟨74507, 2, [(2, 1, cert_2), (37253, 1, cert_37253)]⟩
def cert_74521 : Cert := ⟨74521, 13, [(2, 3, cert_2), (3, 4, cert_3), (5, 1, cert_5), (23, 1, cert_23)]⟩
def cert_74527 : Cert := ⟨74527, 3, [(2, 1, cert_2), (3, 1, cert_3), (12421, 1, cert_12421)]⟩
def cert_74531 : Cert := ⟨74531, 2, [(2, 1, cert_2), (5, 1, cert_5), (29, 1, cert_29), (257, 1, cert_257)]⟩
def cert_74551 : Cert := ⟨74551, 11, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (7, 1, cert_7), (71, 1, cert_71)]⟩
def cert_74561 : Cert := ⟨74561, 3, [(2, 6, cert_2), (5, 1, cert_5), (233, 1, cert_233)]⟩
def cert_74567 : Cert := ⟨74567, 5, [(2, 1, cert_2), (23, 1, cert_23), (1621, 1, cert_1621)]⟩
def cert_74573 : Cert := ⟨74573, 2, [(2, 2, cert_2), (103, 1, cert_103), (181, 1, cert_181)]⟩
def cert_74587 : Cert := ⟨74587, 2, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (401, 1, cert_401)]⟩
def cert_74597 : Cert := ⟨74597, 2, [(2, 2, cert_2), (17, 1, cert_17), (1097, 1, cert_1097)]⟩
def cert_74609 : Cert := ⟨74609, 3, [(2, 4, cert_2), (4663, 1, cert_4663)]⟩
def cert_74611 : Cert := ⟨74611, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (829, 1, cert_829)]⟩
def cert_74623 : Cert := ⟨74623, 3, [(2, 1, cert_2), (3, 1, cert_3), (12437, 1, cert_12437)]⟩
def cert_74653 : Cert := ⟨74653, 2, [(2, 2, cert_2), (3, 1, cert_3), (6221, 1, cert_6221)]⟩
def cert_74687 : Cert := ⟨74687, 5, [(2, 1, cert_2), (107, 1, cert_107), (349, 1, cert_349)]⟩
def cert_74699 : Cert := ⟨74699, 2, [(2, 1, cert_2), (13, 3, cert_13), (17, 1, cert_17)]⟩
def cert_74707 : Cert := ⟨74707, 2, [(2, 1, cert_2), (3, 1, cert_3), (12451, 1, cert_12451)]⟩
def cert_74713 : Cert := ⟨74713, 10, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (283, 1, cert_283)]⟩
def cert_74729 : Cert := ⟨74729, 3, [(2, 3, cert_2), (9341, 1, cert_9341)]⟩
def cert_74731 : Cert := ⟨74731, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (47, 1, cert_47), (53, 1, cert_53)]⟩
def cert_74747 : Cert := ⟨74747, 2, [(2, 1, cert_2), (7, 1, cert_7), (19, 1, cert_19), (281, 1, cert_281)]⟩
def cert_74759 : Cert := ⟨74759, 11, [(2, 1, cert_2), (37379, 1, cert_37379)]⟩
def cert_74761 : Cert := ⟨74761, 19, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (89, 1, cert_89)]⟩
def cert_74771 : Cert := ⟨74771, 2, [(2, 1, cert_2), (5, 1, cert_5), (7477, 1, cert_7477)]⟩
def cert_74779 : Cert := ⟨74779, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 2, cert_11), (103, 1, cert_103)]⟩
def cert_74821 : Cert := ⟨74821, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (29, 1, cert_29), (43, 1, cert_43)]⟩
def cert_74831 : Cert := ⟨74831, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1069, 1, cert_1069)]⟩
def cert_74869 : Cert := ⟨74869, 2, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (367, 1, cert_367)]⟩
def cert_74873 : Cert := ⟨74873, 3, [(2, 3, cert_2), (7, 2, cert_7), (191, 1, cert_191)]⟩
def cert_74887 : Cert := ⟨74887, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1783, 1, cert_1783)]⟩
def cert_74891 : Cert := ⟨74891, 2, [(2, 1, cert_2), (5, 1, cert_5), (7489, 1, cert_7489)]⟩
def cert_74897 : Cert := ⟨74897, 3, [(2, 4, cert_2), (31, 1, cert_31), (151, 1, cert_151)]⟩
def cert_74903 : Cert := ⟨74903, 5, [(2, 1, cert_2), (17, 1, cert_17), (2203, 1, cert_2203)]⟩
def cert_74923 : Cert := ⟨74923, 5, [(2, 1, cert_2), (3, 1, cert_3), (12487, 1, cert_12487)]⟩
def cert_74933 : Cert := ⟨74933, 2, [(2, 2, cert_2), (11, 1, cert_11), (13, 1, cert_13), (131, 1, cert_131)]⟩
def cert_74941 : Cert := ⟨74941, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1249, 1, cert_1249)]⟩
def cert_74959 : Cert := ⟨74959, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (31, 2, cert_31)]⟩
def cert_75011 : Cert := ⟨75011, 6, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (577, 1, cert_577)]⟩
def cert_75013 : Cert := ⟨75013, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 1, cert_19), (47, 1, cert_47)]⟩
def cert_75017 : Cert := ⟨75017, 3, [(2, 3, cert_2), (9377, 1, cert_9377)]⟩
def cert_75029 : Cert := ⟨75029, 2, [(2, 2, cert_2), (18757, 1, cert_18757)]⟩
def cert_75037 : Cert := ⟨75037, 2, [(2, 2, cert_2), (3, 1, cert_3), (13, 2, cert_13), (37, 1, cert_37)]⟩
def cert_75041 : Cert := ⟨75041, 3, [(2, 5, cert_2), (5, 1, cert_5), (7, 1, cert_7), (67, 1, cert_67)]⟩
def cert_75079 : Cert := ⟨75079, 3, [(2, 1, cert_2), (3, 2, cert_3), (43, 1, cert_43), (97, 1, cert_97)]⟩
def cert_75083 : Cert := ⟨75083, 2, [(2, 1, cert_2), (7, 1, cert_7), (31, 1, cert_31), (173, 1, cert_173)]⟩
def cert_75109 : Cert := ⟨75109, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (569, 1, cert_569)]⟩
def cert_75133 : Cert := ⟨75133, 2, [(2, 2, cert_2), (3, 2, cert_3), (2087, 1, cert_2087)]⟩
def cert_75149 : Cert := ⟨75149, 2, [(2, 2, cert_2), (18787, 1, cert_18787)]⟩
def cert_75161 : Cert := ⟨75161, 3, [(2, 3, cert_2), (5, 1, cert_5), (1879, 1, cert_1879)]⟩
def cert_75167 : Cert := ⟨75167, 5, [(2, 1, cert_2), (7, 2, cert_7), (13, 1, cert_13), (59, 1, cert_59)]⟩
def cert_75169 : Cert := ⟨75169, 7, [(2, 5, cert_2), (3, 4, cert_3), (29, 1, cert_29)]⟩
def cert_75181 : Cert := ⟨75181, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (179, 1, cert_179)]⟩
def cert_75193 : Cert := ⟨75193, 7, [(2, 3, cert_2), (3, 1, cert_3), (13, 1, cert_13), (241, 1, cert_241)]⟩
def cert_75209 : Cert := ⟨75209, 3, [(2, 3, cert_2), (7, 1, cert_7), (17, 1, cert_17), (79, 1, cert_79)]⟩
def cert_75211 : Cert := ⟨75211, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (109, 1, cert_109)]⟩
def cert_75217 : Cert := ⟨75217, 5, [(2, 4, cert_2), (3, 1, cert_3), (1567, 1, cert_1567)]⟩
def cert_75223 : Cert := ⟨75223, 3, [(2, 1, cert_2), (3, 3, cert_3), (7, 1, cert_7), (199, 1, cert_199)]⟩
def cert_75227 : Cert := ⟨75227, 2, [(2, 1, cert_2), (29, 1, cert_29), (1297, 1, cert_1297)]⟩
def cert_75253 : Cert := ⟨75253, 2, [(2, 2, cert_2), (3, 1, cert_3), (6271, 1, cert_6271)]⟩
theorem prime_62467 : Nat.Prime 62467 := prime_of_valid (c := cert_62467) (by decide)
theorem prime_62473 : Nat.Prime 62473 := prime_of_valid (c := cert_62473) (by decide)
theorem prime_62477 : Nat.Prime 62477 := prime_of_valid (c := cert_62477) (by decide)
theorem prime_62483 : Nat.Prime 62483 := prime_of_valid (c := cert_62483) (by decide)
theorem prime_62497 : Nat.Prime 62497 := prime_of_valid (c := cert_62497) (by decide)
theorem prime_62501 : Nat.Prime 62501 := prime_of_valid (c := cert_62501) (by decide)
theorem prime_62507 : Nat.Prime 62507 := prime_of_valid (c := cert_62507) (by decide)
theorem prime_62533 : Nat.Prime 62533 := prime_of_valid (c := cert_62533) (by decide)
theorem prime_62539 : Nat.Prime 62539 := prime_of_valid (c := cert_62539) (by decide)
theorem prime_62549 : Nat.Prime 62549 := prime_of_valid (c := cert_62549) (by decide)
theorem prime_62563 : Nat.Prime 62563 := prime_of_valid (c := cert_62563) (by decide)
theorem prime_62581 : Nat.Prime 62581 := prime_of_valid (c := cert_62581) (by decide)
theorem prime_62591 : Nat.Prime 62591 := prime_of_valid (c := cert_62591) (by decide)
theorem prime_62597 : Nat.Prime 62597 := prime_of_valid (c := cert_62597) (by decide)
theorem prime_62603 : Nat.Prime 62603 := prime_of_valid (c := cert_62603) (by decide)
theorem prime_62617 : Nat.Prime 62617 := prime_of_valid (c := cert_62617) (by decide)
theorem prime_62627 : Nat.Prime 62627 := prime_of_valid (c := cert_62627) (by decide)
theorem prime_62633 : Nat.Prime 62633 := prime_of_valid (c := cert_62633) (by decide)
theorem prime_62639 : Nat.Prime 62639 := prime_of_valid (c := cert_62639) (by decide)
theorem prime_62653 : Nat.Prime 62653 := prime_of_valid (c := cert_62653) (by decide)
theorem prime_62659 : Nat.Prime 62659 := prime_of_valid (c := cert_62659) (by decide)
theorem prime_62683 : Nat.Prime 62683 := prime_of_valid (c := cert_62683) (by decide)
theorem prime_62701 : Nat.Prime 62701 := prime_of_valid (c := cert_62701) (by decide)
theorem prime_62723 : Nat.Prime 62723 := prime_of_valid (c := cert_62723) (by decide)
theorem prime_62743 : Nat.Prime 62743 := prime_of_valid (c := cert_62743) (by decide)
theorem prime_62753 : Nat.Prime 62753 := prime_of_valid (c := cert_62753) (by decide)
theorem prime_62761 : Nat.Prime 62761 := prime_of_valid (c := cert_62761) (by decide)
theorem prime_62773 : Nat.Prime 62773 := prime_of_valid (c := cert_62773) (by decide)
theorem prime_62791 : Nat.Prime 62791 := prime_of_valid (c := cert_62791) (by decide)
theorem prime_62801 : Nat.Prime 62801 := prime_of_valid (c := cert_62801) (by decide)
theorem prime_62819 : Nat.Prime 62819 := prime_of_valid (c := cert_62819) (by decide)
theorem prime_62827 : Nat.Prime 62827 := prime_of_valid (c := cert_62827) (by decide)
theorem prime_62851 : Nat.Prime 62851 := prime_of_valid (c := cert_62851) (by decide)
theorem prime_62861 : Nat.Prime 62861 := prime_of_valid (c := cert_62861) (by decide)
theorem prime_62869 : Nat.Prime 62869 := prime_of_valid (c := cert_62869) (by decide)
theorem prime_62873 : Nat.Prime 62873 := prime_of_valid (c := cert_62873) (by decide)
theorem prime_62897 : Nat.Prime 62897 := prime_of_valid (c := cert_62897) (by decide)
theorem prime_62903 : Nat.Prime 62903 := prime_of_valid (c := cert_62903) (by decide)
theorem prime_62921 : Nat.Prime 62921 := prime_of_valid (c := cert_62921) (by decide)
theorem prime_62927 : Nat.Prime 62927 := prime_of_valid (c := cert_62927) (by decide)
theorem prime_62929 : Nat.Prime 62929 := prime_of_valid (c := cert_62929) (by decide)
theorem prime_62939 : Nat.Prime 62939 := prime_of_valid (c := cert_62939) (by decide)
theorem prime_62969 : Nat.Prime 62969 := prime_of_valid (c := cert_62969) (by decide)
theorem prime_62971 : Nat.Prime 62971 := prime_of_valid (c := cert_62971) (by decide)
theorem prime_62981 : Nat.Prime 62981 := prime_of_valid (c := cert_62981) (by decide)
theorem prime_62987 : Nat.Prime 62987 := prime_of_valid (c := cert_62987) (by decide)
theorem prime_62989 : Nat.Prime 62989 := prime_of_valid (c := cert_62989) (by decide)
theorem prime_63029 : Nat.Prime 63029 := prime_of_valid (c := cert_63029) (by decide)
theorem prime_63031 : Nat.Prime 63031 := prime_of_valid (c := cert_63031) (by decide)
theorem prime_63059 : Nat.Prime 63059 := prime_of_valid (c := cert_63059) (by decide)
theorem prime_63067 : Nat.Prime 63067 := prime_of_valid (c := cert_63067) (by decide)
theorem prime_63073 : Nat.Prime 63073 := prime_of_valid (c := cert_63073) (by decide)
theorem prime_63079 : Nat.Prime 63079 := prime_of_valid (c := cert_63079) (by decide)
theorem prime_63097 : Nat.Prime 63097 := prime_of_valid (c := cert_63097) (by decide)
theorem prime_63103 : Nat.Prime 63103 := prime_of_valid (c := cert_63103) (by decide)
theorem prime_63113 : Nat.Prime 63113 := prime_of_valid (c := cert_63113) (by decide)
theorem prime_63127 : Nat.Prime 63127 := prime_of_valid (c := cert_63127) (by decide)
theorem prime_63149 : Nat.Prime 63149 := prime_of_valid (c := cert_63149) (by decide)
theorem prime_63179 : Nat.Prime 63179 := prime_of_valid (c := cert_63179) (by decide)
theorem prime_63197 : Nat.Prime 63197 := prime_of_valid (c := cert_63197) (by decide)
theorem prime_63199 : Nat.Prime 63199 := prime_of_valid (c := cert_63199) (by decide)
theorem prime_63211 : Nat.Prime 63211 := prime_of_valid (c := cert_63211) (by decide)
theorem prime_63241 : Nat.Prime 63241 := prime_of_valid (c := cert_63241) (by decide)
theorem prime_63247 : Nat.Prime 63247 := prime_of_valid (c := cert_63247) (by decide)
theorem prime_63277 : Nat.Prime 63277 := prime_of_valid (c := cert_63277) (by decide)
theorem prime_63281 : Nat.Prime 63281 := prime_of_valid (c := cert_63281) (by decide)
theorem prime_63299 : Nat.Prime 63299 := prime_of_valid (c := cert_63299) (by decide)
theorem prime_63311 : Nat.Prime 63311 := prime_of_valid (c := cert_63311) (by decide)
theorem prime_63313 : Nat.Prime 63313 := prime_of_valid (c := cert_63313) (by decide)
theorem prime_63317 : Nat.Prime 63317 := prime_of_valid (c := cert_63317) (by decide)
theorem prime_63331 : Nat.Prime 63331 := prime_of_valid (c := cert_63331) (by decide)
theorem prime_63337 : Nat.Prime 63337 := prime_of_valid (c := cert_63337) (by decide)
theorem prime_63361 : Nat.Prime 63361 := prime_of_valid (c := cert_63361) (by decide)
theorem prime_63367 : Nat.Prime 63367 := prime_of_valid (c := cert_63367) (by decide)
theorem prime_63377 : Nat.Prime 63377 := prime_of_valid (c := cert_63377) (by decide)
theorem prime_63389 : Nat.Prime 63389 := prime_of_valid (c := cert_63389) (by decide)
theorem prime_63391 : Nat.Prime 63391 := prime_of_valid (c := cert_63391) (by decide)
theorem prime_63409 : Nat.Prime 63409 := prime_of_valid (c := cert_63409) (by decide)
theorem prime_63419 : Nat.Prime 63419 := prime_of_valid (c := cert_63419) (by decide)
theorem prime_63421 : Nat.Prime 63421 := prime_of_valid (c := cert_63421) (by decide)
theorem prime_63439 : Nat.Prime 63439 := prime_of_valid (c := cert_63439) (by decide)
theorem prime_63443 : Nat.Prime 63443 := prime_of_valid (c := cert_63443) (by decide)
theorem prime_63463 : Nat.Prime 63463 := prime_of_valid (c := cert_63463) (by decide)
theorem prime_63467 : Nat.Prime 63467 := prime_of_valid (c := cert_63467) (by decide)
theorem prime_63473 : Nat.Prime 63473 := prime_of_valid (c := cert_63473) (by decide)
theorem prime_63487 : Nat.Prime 63487 := prime_of_valid (c := cert_63487) (by decide)
theorem prime_63499 : Nat.Prime 63499 := prime_of_valid (c := cert_63499) (by decide)
theorem prime_63521 : Nat.Prime 63521 := prime_of_valid (c := cert_63521) (by decide)
theorem prime_63527 : Nat.Prime 63527 := prime_of_valid (c := cert_63527) (by decide)
theorem prime_63533 : Nat.Prime 63533 := prime_of_valid (c := cert_63533) (by decide)
theorem prime_63541 : Nat.Prime 63541 := prime_of_valid (c := cert_63541) (by decide)
theorem prime_63559 : Nat.Prime 63559 := prime_of_valid (c := cert_63559) (by decide)
theorem prime_63577 : Nat.Prime 63577 := prime_of_valid (c := cert_63577) (by decide)
theorem prime_63587 : Nat.Prime 63587 := prime_of_valid (c := cert_63587) (by decide)
theorem prime_63589 : Nat.Prime 63589 := prime_of_valid (c := cert_63589) (by decide)
theorem prime_63599 : Nat.Prime 63599 := prime_of_valid (c := cert_63599) (by decide)
theorem prime_63601 : Nat.Prime 63601 := prime_of_valid (c := cert_63601) (by decide)
theorem prime_63607 : Nat.Prime 63607 := prime_of_valid (c := cert_63607) (by decide)
theorem prime_63611 : Nat.Prime 63611 := prime_of_valid (c := cert_63611) (by decide)
theorem prime_63617 : Nat.Prime 63617 := prime_of_valid (c := cert_63617) (by decide)
theorem prime_63629 : Nat.Prime 63629 := prime_of_valid (c := cert_63629) (by decide)
theorem prime_63647 : Nat.Prime 63647 := prime_of_valid (c := cert_63647) (by decide)
theorem prime_63649 : Nat.Prime 63649 := prime_of_valid (c := cert_63649) (by decide)
theorem prime_63671 : Nat.Prime 63671 := prime_of_valid (c := cert_63671) (by decide)
theorem prime_63689 : Nat.Prime 63689 := prime_of_valid (c := cert_63689) (by decide)
theorem prime_63691 : Nat.Prime 63691 := prime_of_valid (c := cert_63691) (by decide)
theorem prime_63703 : Nat.Prime 63703 := prime_of_valid (c := cert_63703) (by decide)
theorem prime_63709 : Nat.Prime 63709 := prime_of_valid (c := cert_63709) (by decide)
theorem prime_63719 : Nat.Prime 63719 := prime_of_valid (c := cert_63719) (by decide)
theorem prime_63727 : Nat.Prime 63727 := prime_of_valid (c := cert_63727) (by decide)
theorem prime_63737 : Nat.Prime 63737 := prime_of_valid (c := cert_63737) (by decide)
theorem prime_63743 : Nat.Prime 63743 := prime_of_valid (c := cert_63743) (by decide)
theorem prime_63761 : Nat.Prime 63761 := prime_of_valid (c := cert_63761) (by decide)
theorem prime_63773 : Nat.Prime 63773 := prime_of_valid (c := cert_63773) (by decide)
theorem prime_63781 : Nat.Prime 63781 := prime_of_valid (c := cert_63781) (by decide)
theorem prime_63793 : Nat.Prime 63793 := prime_of_valid (c := cert_63793) (by decide)
theorem prime_63799 : Nat.Prime 63799 := prime_of_valid (c := cert_63799) (by decide)
theorem prime_63803 : Nat.Prime 63803 := prime_of_valid (c := cert_63803) (by decide)
theorem prime_63823 : Nat.Prime 63823 := prime_of_valid (c := cert_63823) (by decide)
theorem prime_63839 : Nat.Prime 63839 := prime_of_valid (c := cert_63839) (by decide)
theorem prime_63841 : Nat.Prime 63841 := prime_of_valid (c := cert_63841) (by decide)
theorem prime_63853 : Nat.Prime 63853 := prime_of_valid (c := cert_63853) (by decide)
theorem prime_63857 : Nat.Prime 63857 := prime_of_valid (c := cert_63857) (by decide)
theorem prime_63863 : Nat.Prime 63863 := prime_of_valid (c := cert_63863) (by decide)
theorem prime_63901 : Nat.Prime 63901 := prime_of_valid (c := cert_63901) (by decide)
theorem prime_63907 : Nat.Prime 63907 := prime_of_valid (c := cert_63907) (by decide)
theorem prime_63913 : Nat.Prime 63913 := prime_of_valid (c := cert_63913) (by decide)
theorem prime_63929 : Nat.Prime 63929 := prime_of_valid (c := cert_63929) (by decide)
theorem prime_63949 : Nat.Prime 63949 := prime_of_valid (c := cert_63949) (by decide)
theorem prime_63977 : Nat.Prime 63977 := prime_of_valid (c := cert_63977) (by decide)
theorem prime_63997 : Nat.Prime 63997 := prime_of_valid (c := cert_63997) (by decide)
theorem prime_64007 : Nat.Prime 64007 := prime_of_valid (c := cert_64007) (by decide)
theorem prime_64013 : Nat.Prime 64013 := prime_of_valid (c := cert_64013) (by decide)
theorem prime_64019 : Nat.Prime 64019 := prime_of_valid (c := cert_64019) (by decide)
theorem prime_64033 : Nat.Prime 64033 := prime_of_valid (c := cert_64033) (by decide)
theorem prime_64037 : Nat.Prime 64037 := prime_of_valid (c := cert_64037) (by decide)
theorem prime_64063 : Nat.Prime 64063 := prime_of_valid (c := cert_64063) (by decide)
theorem prime_64067 : Nat.Prime 64067 := prime_of_valid (c := cert_64067) (by decide)
theorem prime_64081 : Nat.Prime 64081 := prime_of_valid (c := cert_64081) (by decide)
theorem prime_64091 : Nat.Prime 64091 := prime_of_valid (c := cert_64091) (by decide)
theorem prime_64109 : Nat.Prime 64109 := prime_of_valid (c := cert_64109) (by decide)
theorem prime_64123 : Nat.Prime 64123 := prime_of_valid (c := cert_64123) (by decide)
theorem prime_64151 : Nat.Prime 64151 := prime_of_valid (c := cert_64151) (by decide)
theorem prime_64153 : Nat.Prime 64153 := prime_of_valid (c := cert_64153) (by decide)
theorem prime_64157 : Nat.Prime 64157 := prime_of_valid (c := cert_64157) (by decide)
theorem prime_64171 : Nat.Prime 64171 := prime_of_valid (c := cert_64171) (by decide)
theorem prime_64189 : Nat.Prime 64189 := prime_of_valid (c := cert_64189) (by decide)
theorem prime_64217 : Nat.Prime 64217 := prime_of_valid (c := cert_64217) (by decide)
theorem prime_64223 : Nat.Prime 64223 := prime_of_valid (c := cert_64223) (by decide)
theorem prime_64271 : Nat.Prime 64271 := prime_of_valid (c := cert_64271) (by decide)
theorem prime_64279 : Nat.Prime 64279 := prime_of_valid (c := cert_64279) (by decide)
theorem prime_64301 : Nat.Prime 64301 := prime_of_valid (c := cert_64301) (by decide)
theorem prime_64303 : Nat.Prime 64303 := prime_of_valid (c := cert_64303) (by decide)
theorem prime_64319 : Nat.Prime 64319 := prime_of_valid (c := cert_64319) (by decide)
theorem prime_64327 : Nat.Prime 64327 := prime_of_valid (c := cert_64327) (by decide)
theorem prime_64333 : Nat.Prime 64333 := prime_of_valid (c := cert_64333) (by decide)
theorem prime_64373 : Nat.Prime 64373 := prime_of_valid (c := cert_64373) (by decide)
theorem prime_64381 : Nat.Prime 64381 := prime_of_valid (c := cert_64381) (by decide)
theorem prime_64399 : Nat.Prime 64399 := prime_of_valid (c := cert_64399) (by decide)
theorem prime_64403 : Nat.Prime 64403 := prime_of_valid (c := cert_64403) (by decide)
theorem prime_64433 : Nat.Prime 64433 := prime_of_valid (c := cert_64433) (by decide)
theorem prime_64439 : Nat.Prime 64439 := prime_of_valid (c := cert_64439) (by decide)
theorem prime_64451 : Nat.Prime 64451 := prime_of_valid (c := cert_64451) (by decide)
theorem prime_64453 : Nat.Prime 64453 := prime_of_valid (c := cert_64453) (by decide)
theorem prime_64483 : Nat.Prime 64483 := prime_of_valid (c := cert_64483) (by decide)
theorem prime_64489 : Nat.Prime 64489 := prime_of_valid (c := cert_64489) (by decide)
theorem prime_64499 : Nat.Prime 64499 := prime_of_valid (c := cert_64499) (by decide)
theorem prime_64513 : Nat.Prime 64513 := prime_of_valid (c := cert_64513) (by decide)
theorem prime_64553 : Nat.Prime 64553 := prime_of_valid (c := cert_64553) (by decide)
theorem prime_64577 : Nat.Prime 64577 := prime_of_valid (c := cert_64577) (by decide)
theorem prime_64579 : Nat.Prime 64579 := prime_of_valid (c := cert_64579) (by decide)
theorem prime_64591 : Nat.Prime 64591 := prime_of_valid (c := cert_64591) (by decide)
theorem prime_64601 : Nat.Prime 64601 := prime_of_valid (c := cert_64601) (by decide)
theorem prime_64609 : Nat.Prime 64609 := prime_of_valid (c := cert_64609) (by decide)
theorem prime_64613 : Nat.Prime 64613 := prime_of_valid (c := cert_64613) (by decide)
theorem prime_64621 : Nat.Prime 64621 := prime_of_valid (c := cert_64621) (by decide)
theorem prime_64627 : Nat.Prime 64627 := prime_of_valid (c := cert_64627) (by decide)
theorem prime_64633 : Nat.Prime 64633 := prime_of_valid (c := cert_64633) (by decide)
theorem prime_64661 : Nat.Prime 64661 := prime_of_valid (c := cert_64661) (by decide)
theorem prime_64663 : Nat.Prime 64663 := prime_of_valid (c := cert_64663) (by decide)
theorem prime_64667 : Nat.Prime 64667 := prime_of_valid (c := cert_64667) (by decide)
theorem prime_64679 : Nat.Prime 64679 := prime_of_valid (c := cert_64679) (by decide)
theorem prime_64693 : Nat.Prime 64693 := prime_of_valid (c := cert_64693) (by decide)
theorem prime_64709 : Nat.Prime 64709 := prime_of_valid (c := cert_64709) (by decide)
theorem prime_64717 : Nat.Prime 64717 := prime_of_valid (c := cert_64717) (by decide)
theorem prime_64747 : Nat.Prime 64747 := prime_of_valid (c := cert_64747) (by decide)
theorem prime_64763 : Nat.Prime 64763 := prime_of_valid (c := cert_64763) (by decide)
theorem prime_64781 : Nat.Prime 64781 := prime_of_valid (c := cert_64781) (by decide)
theorem prime_64783 : Nat.Prime 64783 := prime_of_valid (c := cert_64783) (by decide)
theorem prime_64793 : Nat.Prime 64793 := prime_of_valid (c := cert_64793) (by decide)
theorem prime_64817 : Nat.Prime 64817 := prime_of_valid (c := cert_64817) (by decide)
theorem prime_64849 : Nat.Prime 64849 := prime_of_valid (c := cert_64849) (by decide)
theorem prime_64853 : Nat.Prime 64853 := prime_of_valid (c := cert_64853) (by decide)
theorem prime_64871 : Nat.Prime 64871 := prime_of_valid (c := cert_64871) (by decide)
theorem prime_64877 : Nat.Prime 64877 := prime_of_valid (c := cert_64877) (by decide)
theorem prime_64879 : Nat.Prime 64879 := prime_of_valid (c := cert_64879) (by decide)
theorem prime_64891 : Nat.Prime 64891 := prime_of_valid (c := cert_64891) (by decide)
theorem prime_64919 : Nat.Prime 64919 := prime_of_valid (c := cert_64919) (by decide)
theorem prime_64921 : Nat.Prime 64921 := prime_of_valid (c := cert_64921) (by decide)
theorem prime_64927 : Nat.Prime 64927 := prime_of_valid (c := cert_64927) (by decide)
theorem prime_64937 : Nat.Prime 64937 := prime_of_valid (c := cert_64937) (by decide)
theorem prime_64951 : Nat.Prime 64951 := prime_of_valid (c := cert_64951) (by decide)
theorem prime_64997 : Nat.Prime 64997 := prime_of_valid (c := cert_64997) (by decide)
theorem prime_65003 : Nat.Prime 65003 := prime_of_valid (c := cert_65003) (by decide)
theorem prime_65011 : Nat.Prime 65011 := prime_of_valid (c := cert_65011) (by decide)
theorem prime_65027 : Nat.Prime 65027 := prime_of_valid (c := cert_65027) (by decide)
theorem prime_65029 : Nat.Prime 65029 := prime_of_valid (c := cert_65029) (by decide)
theorem prime_65033 : Nat.Prime 65033 := prime_of_valid (c := cert_65033) (by decide)
theorem prime_65053 : Nat.Prime 65053 := prime_of_valid (c := cert_65053) (by decide)
theorem prime_65063 : Nat.Prime 65063 := prime_of_valid (c := cert_65063) (by decide)
theorem prime_65071 : Nat.Prime 65071 := prime_of_valid (c := cert_65071) (by decide)
theorem prime_65089 : Nat.Prime 65089 := prime_of_valid (c := cert_65089) (by decide)
theorem prime_65099 : Nat.Prime 65099 := prime_of_valid (c := cert_65099) (by decide)
theorem prime_65111 : Nat.Prime 65111 := prime_of_valid (c := cert_65111) (by decide)
theorem prime_65119 : Nat.Prime 65119 := prime_of_valid (c := cert_65119) (by decide)
theorem prime_65123 : Nat.Prime 65123 := prime_of_valid (c := cert_65123) (by decide)
theorem prime_65129 : Nat.Prime 65129 := prime_of_valid (c := cert_65129) (by decide)
theorem prime_65141 : Nat.Prime 65141 := prime_of_valid (c := cert_65141) (by decide)
theorem prime_65147 : Nat.Prime 65147 := prime_of_valid (c := cert_65147) (by decide)
theorem prime_65167 : Nat.Prime 65167 := prime_of_valid (c := cert_65167) (by decide)
theorem prime_65171 : Nat.Prime 65171 := prime_of_valid (c := cert_65171) (by decide)
theorem prime_65173 : Nat.Prime 65173 := prime_of_valid (c := cert_65173) (by decide)
theorem prime_65179 : Nat.Prime 65179 := prime_of_valid (c := cert_65179) (by decide)
theorem prime_65183 : Nat.Prime 65183 := prime_of_valid (c := cert_65183) (by decide)
theorem prime_65203 : Nat.Prime 65203 := prime_of_valid (c := cert_65203) (by decide)
theorem prime_65257 : Nat.Prime 65257 := prime_of_valid (c := cert_65257) (by decide)
theorem prime_65267 : Nat.Prime 65267 := prime_of_valid (c := cert_65267) (by decide)
theorem prime_65269 : Nat.Prime 65269 := prime_of_valid (c := cert_65269) (by decide)
theorem prime_65287 : Nat.Prime 65287 := prime_of_valid (c := cert_65287) (by decide)
theorem prime_65293 : Nat.Prime 65293 := prime_of_valid (c := cert_65293) (by decide)
theorem prime_65309 : Nat.Prime 65309 := prime_of_valid (c := cert_65309) (by decide)
theorem prime_65323 : Nat.Prime 65323 := prime_of_valid (c := cert_65323) (by decide)
theorem prime_65327 : Nat.Prime 65327 := prime_of_valid (c := cert_65327) (by decide)
theorem prime_65353 : Nat.Prime 65353 := prime_of_valid (c := cert_65353) (by decide)
theorem prime_65357 : Nat.Prime 65357 := prime_of_valid (c := cert_65357) (by decide)
theorem prime_65371 : Nat.Prime 65371 := prime_of_valid (c := cert_65371) (by decide)
theorem prime_65381 : Nat.Prime 65381 := prime_of_valid (c := cert_65381) (by decide)
theorem prime_65393 : Nat.Prime 65393 := prime_of_valid (c := cert_65393) (by decide)
theorem prime_65407 : Nat.Prime 65407 := prime_of_valid (c := cert_65407) (by decide)
theorem prime_65413 : Nat.Prime 65413 := prime_of_valid (c := cert_65413) (by decide)
theorem prime_65419 : Nat.Prime 65419 := prime_of_valid (c := cert_65419) (by decide)
theorem prime_65437 : Nat.Prime 65437 := prime_of_valid (c := cert_65437) (by decide)
theorem prime_65447 : Nat.Prime 65447 := prime_of_valid (c := cert_65447) (by decide)
theorem prime_65449 : Nat.Prime 65449 := prime_of_valid (c := cert_65449) (by decide)
theorem prime_65479 : Nat.Prime 65479 := prime_of_valid (c := cert_65479) (by decide)
theorem prime_65521 : Nat.Prime 65521 := prime_of_valid (c := cert_65521) (by decide)
theorem prime_65537 : Nat.Prime 65537 := prime_of_valid (c := cert_65537) (by decide)
theorem prime_65539 : Nat.Prime 65539 := prime_of_valid (c := cert_65539) (by decide)
theorem prime_65543 : Nat.Prime 65543 := prime_of_valid (c := cert_65543) (by decide)
theorem prime_65551 : Nat.Prime 65551 := prime_of_valid (c := cert_65551) (by decide)
theorem prime_65557 : Nat.Prime 65557 := prime_of_valid (c := cert_65557) (by decide)
theorem prime_65563 : Nat.Prime 65563 := prime_of_valid (c := cert_65563) (by decide)
theorem prime_65579 : Nat.Prime 65579 := prime_of_valid (c := cert_65579) (by decide)
theorem prime_65581 : Nat.Prime 65581 := prime_of_valid (c := cert_65581) (by decide)
theorem prime_65587 : Nat.Prime 65587 := prime_of_valid (c := cert_65587) (by decide)
theorem prime_65609 : Nat.Prime 65609 := prime_of_valid (c := cert_65609) (by decide)
theorem prime_65617 : Nat.Prime 65617 := prime_of_valid (c := cert_65617) (by decide)
theorem prime_65629 : Nat.Prime 65629 := prime_of_valid (c := cert_65629) (by decide)
theorem prime_65633 : Nat.Prime 65633 := prime_of_valid (c := cert_65633) (by decide)
theorem prime_65647 : Nat.Prime 65647 := prime_of_valid (c := cert_65647) (by decide)
theorem prime_65651 : Nat.Prime 65651 := prime_of_valid (c := cert_65651) (by decide)
theorem prime_65657 : Nat.Prime 65657 := prime_of_valid (c := cert_65657) (by decide)
theorem prime_65677 : Nat.Prime 65677 := prime_of_valid (c := cert_65677) (by decide)
theorem prime_65687 : Nat.Prime 65687 := prime_of_valid (c := cert_65687) (by decide)
theorem prime_65699 : Nat.Prime 65699 := prime_of_valid (c := cert_65699) (by decide)
theorem prime_65707 : Nat.Prime 65707 := prime_of_valid (c := cert_65707) (by decide)
theorem prime_65713 : Nat.Prime 65713 := prime_of_valid (c := cert_65713) (by decide)
theorem prime_65717 : Nat.Prime 65717 := prime_of_valid (c := cert_65717) (by decide)
theorem prime_65719 : Nat.Prime 65719 := prime_of_valid (c := cert_65719) (by decide)
theorem prime_65729 : Nat.Prime 65729 := prime_of_valid (c := cert_65729) (by decide)
theorem prime_65731 : Nat.Prime 65731 := prime_of_valid (c := cert_65731) (by decide)
theorem prime_65761 : Nat.Prime 65761 := prime_of_valid (c := cert_65761) (by decide)
theorem prime_65777 : Nat.Prime 65777 := prime_of_valid (c := cert_65777) (by decide)
theorem prime_65789 : Nat.Prime 65789 := prime_of_valid (c := cert_65789) (by decide)
theorem prime_65809 : Nat.Prime 65809 := prime_of_valid (c := cert_65809) (by decide)
theorem prime_65827 : Nat.Prime 65827 := prime_of_valid (c := cert_65827) (by decide)
theorem prime_65831 : Nat.Prime 65831 := prime_of_valid (c := cert_65831) (by decide)
theorem prime_65837 : Nat.Prime 65837 := prime_of_valid (c := cert_65837) (by decide)
theorem prime_65839 : Nat.Prime 65839 := prime_of_valid (c := cert_65839) (by decide)
theorem prime_65843 : Nat.Prime 65843 := prime_of_valid (c := cert_65843) (by decide)
theorem prime_65851 : Nat.Prime 65851 := prime_of_valid (c := cert_65851) (by decide)
theorem prime_65867 : Nat.Prime 65867 := prime_of_valid (c := cert_65867) (by decide)
theorem prime_65881 : Nat.Prime 65881 := prime_of_valid (c := cert_65881) (by decide)
theorem prime_65899 : Nat.Prime 65899 := prime_of_valid (c := cert_65899) (by decide)
theorem prime_65921 : Nat.Prime 65921 := prime_of_valid (c := cert_65921) (by decide)
theorem prime_65927 : Nat.Prime 65927 := prime_of_valid (c := cert_65927) (by decide)
theorem prime_65929 : Nat.Prime 65929 := prime_of_valid (c := cert_65929) (by decide)
theorem prime_65951 : Nat.Prime 65951 := prime_of_valid (c := cert_65951) (by decide)
theorem prime_65957 : Nat.Prime 65957 := prime_of_valid (c := cert_65957) (by decide)
theorem prime_65963 : Nat.Prime 65963 := prime_of_valid (c := cert_65963) (by decide)
theorem prime_65981 : Nat.Prime 65981 := prime_of_valid (c := cert_65981) (by decide)
theorem prime_65983 : Nat.Prime 65983 := prime_of_valid (c := cert_65983) (by decide)
theorem prime_65993 : Nat.Prime 65993 := prime_of_valid (c := cert_65993) (by decide)
theorem prime_66029 : Nat.Prime 66029 := prime_of_valid (c := cert_66029) (by decide)
theorem prime_66037 : Nat.Prime 66037 := prime_of_valid (c := cert_66037) (by decide)
theorem prime_66041 : Nat.Prime 66041 := prime_of_valid (c := cert_66041) (by decide)
theorem prime_66047 : Nat.Prime 66047 := prime_of_valid (c := cert_66047) (by decide)
theorem prime_66067 : Nat.Prime 66067 := prime_of_valid (c := cert_66067) (by decide)
theorem prime_66071 : Nat.Prime 66071 := prime_of_valid (c := cert_66071) (by decide)
theorem prime_66083 : Nat.Prime 66083 := prime_of_valid (c := cert_66083) (by decide)
theorem prime_66089 : Nat.Prime 66089 := prime_of_valid (c := cert_66089) (by decide)
theorem prime_66103 : Nat.Prime 66103 := prime_of_valid (c := cert_66103) (by decide)
theorem prime_66107 : Nat.Prime 66107 := prime_of_valid (c := cert_66107) (by decide)
theorem prime_66109 : Nat.Prime 66109 := prime_of_valid (c := cert_66109) (by decide)
theorem prime_66137 : Nat.Prime 66137 := prime_of_valid (c := cert_66137) (by decide)
theorem prime_66161 : Nat.Prime 66161 := prime_of_valid (c := cert_66161) (by decide)
theorem prime_66173 : Nat.Prime 66173 := prime_of_valid (c := cert_66173) (by decide)
theorem prime_66179 : Nat.Prime 66179 := prime_of_valid (c := cert_66179) (by decide)
theorem prime_66191 : Nat.Prime 66191 := prime_of_valid (c := cert_66191) (by decide)
theorem prime_66221 : Nat.Prime 66221 := prime_of_valid (c := cert_66221) (by decide)
theorem prime_66271 : Nat.Prime 66271 := prime_of_valid (c := cert_66271) (by decide)
theorem prime_66293 : Nat.Prime 66293 := prime_of_valid (c := cert_66293) (by decide)
theorem prime_66301 : Nat.Prime 66301 := prime_of_valid (c := cert_66301) (by decide)
theorem prime_66337 : Nat.Prime 66337 := prime_of_valid (c := cert_66337) (by decide)
theorem prime_66343 : Nat.Prime 66343 := prime_of_valid (c := cert_66343) (by decide)
theorem prime_66347 : Nat.Prime 66347 := prime_of_valid (c := cert_66347) (by decide)
theorem prime_66359 : Nat.Prime 66359 := prime_of_valid (c := cert_66359) (by decide)
theorem prime_66361 : Nat.Prime 66361 := prime_of_valid (c := cert_66361) (by decide)
theorem prime_66373 : Nat.Prime 66373 := prime_of_valid (c := cert_66373) (by decide)
theorem prime_66403 : Nat.Prime 66403 := prime_of_valid (c := cert_66403) (by decide)
theorem prime_66413 : Nat.Prime 66413 := prime_of_valid (c := cert_66413) (by decide)
theorem prime_66431 : Nat.Prime 66431 := prime_of_valid (c := cert_66431) (by decide)
theorem prime_66449 : Nat.Prime 66449 := prime_of_valid (c := cert_66449) (by decide)
theorem prime_66457 : Nat.Prime 66457 := prime_of_valid (c := cert_66457) (by decide)
theorem prime_66463 : Nat.Prime 66463 := prime_of_valid (c := cert_66463) (by decide)
theorem prime_66499 : Nat.Prime 66499 := prime_of_valid (c := cert_66499) (by decide)
theorem prime_66509 : Nat.Prime 66509 := prime_of_valid (c := cert_66509) (by decide)
theorem prime_66523 : Nat.Prime 66523 := prime_of_valid (c := cert_66523) (by decide)
theorem prime_66529 : Nat.Prime 66529 := prime_of_valid (c := cert_66529) (by decide)
theorem prime_66533 : Nat.Prime 66533 := prime_of_valid (c := cert_66533) (by decide)
theorem prime_66541 : Nat.Prime 66541 := prime_of_valid (c := cert_66541) (by decide)
theorem prime_66553 : Nat.Prime 66553 := prime_of_valid (c := cert_66553) (by decide)
theorem prime_66569 : Nat.Prime 66569 := prime_of_valid (c := cert_66569) (by decide)
theorem prime_66571 : Nat.Prime 66571 := prime_of_valid (c := cert_66571) (by decide)
theorem prime_66587 : Nat.Prime 66587 := prime_of_valid (c := cert_66587) (by decide)
theorem prime_66593 : Nat.Prime 66593 := prime_of_valid (c := cert_66593) (by decide)
theorem prime_66601 : Nat.Prime 66601 := prime_of_valid (c := cert_66601) (by decide)
theorem prime_66617 : Nat.Prime 66617 := prime_of_valid (c := cert_66617) (by decide)
theorem prime_66629 : Nat.Prime 66629 := prime_of_valid (c := cert_66629) (by decide)
theorem prime_66643 : Nat.Prime 66643 := prime_of_valid (c := cert_66643) (by decide)
theorem prime_66653 : Nat.Prime 66653 := prime_of_valid (c := cert_66653) (by decide)
theorem prime_66683 : Nat.Prime 66683 := prime_of_valid (c := cert_66683) (by decide)
theorem prime_66701 : Nat.Prime 66701 := prime_of_valid (c := cert_66701) (by decide)
theorem prime_66713 : Nat.Prime 66713 := prime_of_valid (c := cert_66713) (by decide)
theorem prime_66721 : Nat.Prime 66721 := prime_of_valid (c := cert_66721) (by decide)
theorem prime_66733 : Nat.Prime 66733 := prime_of_valid (c := cert_66733) (by decide)
theorem prime_66739 : Nat.Prime 66739 := prime_of_valid (c := cert_66739) (by decide)
theorem prime_66749 : Nat.Prime 66749 := prime_of_valid (c := cert_66749) (by decide)
theorem prime_66751 : Nat.Prime 66751 := prime_of_valid (c := cert_66751) (by decide)
theorem prime_66763 : Nat.Prime 66763 := prime_of_valid (c := cert_66763) (by decide)
theorem prime_66791 : Nat.Prime 66791 := prime_of_valid (c := cert_66791) (by decide)
theorem prime_66797 : Nat.Prime 66797 := prime_of_valid (c := cert_66797) (by decide)
theorem prime_66809 : Nat.Prime 66809 := prime_of_valid (c := cert_66809) (by decide)
theorem prime_66821 : Nat.Prime 66821 := prime_of_valid (c := cert_66821) (by decide)
theorem prime_66841 : Nat.Prime 66841 := prime_of_valid (c := cert_66841) (by decide)
theorem prime_66853 : Nat.Prime 66853 := prime_of_valid (c := cert_66853) (by decide)
theorem prime_66863 : Nat.Prime 66863 := prime_of_valid (c := cert_66863) (by decide)
theorem prime_66877 : Nat.Prime 66877 := prime_of_valid (c := cert_66877) (by decide)
theorem prime_66883 : Nat.Prime 66883 := prime_of_valid (c := cert_66883) (by decide)
theorem prime_66919 : Nat.Prime 66919 := prime_of_valid (c := cert_66919) (by decide)
theorem prime_66931 : Nat.Prime 66931 := prime_of_valid (c := cert_66931) (by decide)
theorem prime_66943 : Nat.Prime 66943 := prime_of_valid (c := cert_66943) (by decide)
theorem prime_66947 : Nat.Prime 66947 := prime_of_valid (c := cert_66947) (by decide)
theorem prime_66949 : Nat.Prime 66949 := prime_of_valid (c := cert_66949) (by decide)
theorem prime_66959 : Nat.Prime 66959 := prime_of_valid (c := cert_66959) (by decide)
theorem prime_66973 : Nat.Prime 66973 := prime_of_valid (c := cert_66973) (by decide)
theorem prime_66977 : Nat.Prime 66977 := prime_of_valid (c := cert_66977) (by decide)
theorem prime_67003 : Nat.Prime 67003 := prime_of_valid (c := cert_67003) (by decide)
theorem prime_67021 : Nat.Prime 67021 := prime_of_valid (c := cert_67021) (by decide)
theorem prime_67033 : Nat.Prime 67033 := prime_of_valid (c := cert_67033) (by decide)
theorem prime_67043 : Nat.Prime 67043 := prime_of_valid (c := cert_67043) (by decide)
theorem prime_67049 : Nat.Prime 67049 := prime_of_valid (c := cert_67049) (by decide)
theorem prime_67073 : Nat.Prime 67073 := prime_of_valid (c := cert_67073) (by decide)
theorem prime_67079 : Nat.Prime 67079 := prime_of_valid (c := cert_67079) (by decide)
theorem prime_67103 : Nat.Prime 67103 := prime_of_valid (c := cert_67103) (by decide)
theorem prime_67121 : Nat.Prime 67121 := prime_of_valid (c := cert_67121) (by decide)
theorem prime_67129 : Nat.Prime 67129 := prime_of_valid (c := cert_67129) (by decide)
theorem prime_67139 : Nat.Prime 67139 := prime_of_valid (c := cert_67139) (by decide)
theorem prime_67153 : Nat.Prime 67153 := prime_of_valid (c := cert_67153) (by decide)
theorem prime_67157 : Nat.Prime 67157 := prime_of_valid (c := cert_67157) (by decide)
theorem prime_67169 : Nat.Prime 67169 := prime_of_valid (c := cert_67169) (by decide)
theorem prime_67181 : Nat.Prime 67181 := prime_of_valid (c := cert_67181) (by decide)
theorem prime_67187 : Nat.Prime 67187 := prime_of_valid (c := cert_67187) (by decide)
theorem prime_67189 : Nat.Prime 67189 := prime_of_valid (c := cert_67189) (by decide)
theorem prime_67211 : Nat.Prime 67211 := prime_of_valid (c := cert_67211) (by decide)
theorem prime_67213 : Nat.Prime 67213 := prime_of_valid (c := cert_67213) (by decide)
theorem prime_67217 : Nat.Prime 67217 := prime_of_valid (c := cert_67217) (by decide)
theorem prime_67219 : Nat.Prime 67219 := prime_of_valid (c := cert_67219) (by decide)
theorem prime_67231 : Nat.Prime 67231 := prime_of_valid (c := cert_67231) (by decide)
theorem prime_67247 : Nat.Prime 67247 := prime_of_valid (c := cert_67247) (by decide)
theorem prime_67261 : Nat.Prime 67261 := prime_of_valid (c := cert_67261) (by decide)
theorem prime_67271 : Nat.Prime 67271 := prime_of_valid (c := cert_67271) (by decide)
theorem prime_67273 : Nat.Prime 67273 := prime_of_valid (c := cert_67273) (by decide)
theorem prime_67307 : Nat.Prime 67307 := prime_of_valid (c := cert_67307) (by decide)
theorem prime_67339 : Nat.Prime 67339 := prime_of_valid (c := cert_67339) (by decide)
theorem prime_67349 : Nat.Prime 67349 := prime_of_valid (c := cert_67349) (by decide)
theorem prime_67369 : Nat.Prime 67369 := prime_of_valid (c := cert_67369) (by decide)
theorem prime_67391 : Nat.Prime 67391 := prime_of_valid (c := cert_67391) (by decide)
theorem prime_67399 : Nat.Prime 67399 := prime_of_valid (c := cert_67399) (by decide)
theorem prime_67409 : Nat.Prime 67409 := prime_of_valid (c := cert_67409) (by decide)
theorem prime_67421 : Nat.Prime 67421 := prime_of_valid (c := cert_67421) (by decide)
theorem prime_67427 : Nat.Prime 67427 := prime_of_valid (c := cert_67427) (by decide)
theorem prime_67433 : Nat.Prime 67433 := prime_of_valid (c := cert_67433) (by decide)
theorem prime_67453 : Nat.Prime 67453 := prime_of_valid (c := cert_67453) (by decide)
theorem prime_67477 : Nat.Prime 67477 := prime_of_valid (c := cert_67477) (by decide)
theorem prime_67481 : Nat.Prime 67481 := prime_of_valid (c := cert_67481) (by decide)
theorem prime_67489 : Nat.Prime 67489 := prime_of_valid (c := cert_67489) (by decide)
theorem prime_67493 : Nat.Prime 67493 := prime_of_valid (c := cert_67493) (by decide)
theorem prime_67499 : Nat.Prime 67499 := prime_of_valid (c := cert_67499) (by decide)
theorem prime_67523 : Nat.Prime 67523 := prime_of_valid (c := cert_67523) (by decide)
theorem prime_67531 : Nat.Prime 67531 := prime_of_valid (c := cert_67531) (by decide)
theorem prime_67537 : Nat.Prime 67537 := prime_of_valid (c := cert_67537) (by decide)
theorem prime_67547 : Nat.Prime 67547 := prime_of_valid (c := cert_67547) (by decide)
theorem prime_67559 : Nat.Prime 67559 := prime_of_valid (c := cert_67559) (by decide)
theorem prime_67567 : Nat.Prime 67567 := prime_of_valid (c := cert_67567) (by decide)
theorem prime_67577 : Nat.Prime 67577 := prime_of_valid (c := cert_67577) (by decide)
theorem prime_67579 : Nat.Prime 67579 := prime_of_valid (c := cert_67579) (by decide)
theorem prime_67589 : Nat.Prime 67589 := prime_of_valid (c := cert_67589) (by decide)
theorem prime_67601 : Nat.Prime 67601 := prime_of_valid (c := cert_67601) (by decide)
theorem prime_67619 : Nat.Prime 67619 := prime_of_valid (c := cert_67619) (by decide)
theorem prime_67631 : Nat.Prime 67631 := prime_of_valid (c := cert_67631) (by decide)
theorem prime_67679 : Nat.Prime 67679 := prime_of_valid (c := cert_67679) (by decide)
theorem prime_67699 : Nat.Prime 67699 := prime_of_valid (c := cert_67699) (by decide)
theorem prime_67709 : Nat.Prime 67709 := prime_of_valid (c := cert_67709) (by decide)
theorem prime_67723 : Nat.Prime 67723 := prime_of_valid (c := cert_67723) (by decide)
theorem prime_67733 : Nat.Prime 67733 := prime_of_valid (c := cert_67733) (by decide)
theorem prime_67741 : Nat.Prime 67741 := prime_of_valid (c := cert_67741) (by decide)
theorem prime_67751 : Nat.Prime 67751 := prime_of_valid (c := cert_67751) (by decide)
theorem prime_67757 : Nat.Prime 67757 := prime_of_valid (c := cert_67757) (by decide)
theorem prime_67763 : Nat.Prime 67763 := prime_of_valid (c := cert_67763) (by decide)
theorem prime_67777 : Nat.Prime 67777 := prime_of_valid (c := cert_67777) (by decide)
theorem prime_67783 : Nat.Prime 67783 := prime_of_valid (c := cert_67783) (by decide)
theorem prime_67789 : Nat.Prime 67789 := prime_of_valid (c := cert_67789) (by decide)
theorem prime_67807 : Nat.Prime 67807 := prime_of_valid (c := cert_67807) (by decide)
theorem prime_67819 : Nat.Prime 67819 := prime_of_valid (c := cert_67819) (by decide)
theorem prime_67829 : Nat.Prime 67829 := prime_of_valid (c := cert_67829) (by decide)
theorem prime_67843 : Nat.Prime 67843 := prime_of_valid (c := cert_67843) (by decide)
theorem prime_67853 : Nat.Prime 67853 := prime_of_valid (c := cert_67853) (by decide)
theorem prime_67867 : Nat.Prime 67867 := prime_of_valid (c := cert_67867) (by decide)
theorem prime_67883 : Nat.Prime 67883 := prime_of_valid (c := cert_67883) (by decide)
theorem prime_67891 : Nat.Prime 67891 := prime_of_valid (c := cert_67891) (by decide)
theorem prime_67927 : Nat.Prime 67927 := prime_of_valid (c := cert_67927) (by decide)
theorem prime_67931 : Nat.Prime 67931 := prime_of_valid (c := cert_67931) (by decide)
theorem prime_67933 : Nat.Prime 67933 := prime_of_valid (c := cert_67933) (by decide)
theorem prime_67939 : Nat.Prime 67939 := prime_of_valid (c := cert_67939) (by decide)
theorem prime_67943 : Nat.Prime 67943 := prime_of_valid (c := cert_67943) (by decide)
theorem prime_67957 : Nat.Prime 67957 := prime_of_valid (c := cert_67957) (by decide)
theorem prime_67961 : Nat.Prime 67961 := prime_of_valid (c := cert_67961) (by decide)
theorem prime_67967 : Nat.Prime 67967 := prime_of_valid (c := cert_67967) (by decide)
theorem prime_67979 : Nat.Prime 67979 := prime_of_valid (c := cert_67979) (by decide)
theorem prime_67993 : Nat.Prime 67993 := prime_of_valid (c := cert_67993) (by decide)
theorem prime_68023 : Nat.Prime 68023 := prime_of_valid (c := cert_68023) (by decide)
theorem prime_68041 : Nat.Prime 68041 := prime_of_valid (c := cert_68041) (by decide)
theorem prime_68053 : Nat.Prime 68053 := prime_of_valid (c := cert_68053) (by decide)
theorem prime_68059 : Nat.Prime 68059 := prime_of_valid (c := cert_68059) (by decide)
theorem prime_68087 : Nat.Prime 68087 := prime_of_valid (c := cert_68087) (by decide)
theorem prime_68099 : Nat.Prime 68099 := prime_of_valid (c := cert_68099) (by decide)
theorem prime_68111 : Nat.Prime 68111 := prime_of_valid (c := cert_68111) (by decide)
theorem prime_68113 : Nat.Prime 68113 := prime_of_valid (c := cert_68113) (by decide)
theorem prime_68141 : Nat.Prime 68141 := prime_of_valid (c := cert_68141) (by decide)
theorem prime_68147 : Nat.Prime 68147 := prime_of_valid (c := cert_68147) (by decide)
theorem prime_68161 : Nat.Prime 68161 := prime_of_valid (c := cert_68161) (by decide)
theorem prime_68171 : Nat.Prime 68171 := prime_of_valid (c := cert_68171) (by decide)
theorem prime_68207 : Nat.Prime 68207 := prime_of_valid (c := cert_68207) (by decide)
theorem prime_68209 : Nat.Prime 68209 := prime_of_valid (c := cert_68209) (by decide)
theorem prime_68219 : Nat.Prime 68219 := prime_of_valid (c := cert_68219) (by decide)
theorem prime_68227 : Nat.Prime 68227 := prime_of_valid (c := cert_68227) (by decide)
theorem prime_68239 : Nat.Prime 68239 := prime_of_valid (c := cert_68239) (by decide)
theorem prime_68261 : Nat.Prime 68261 := prime_of_valid (c := cert_68261) (by decide)
theorem prime_68279 : Nat.Prime 68279 := prime_of_valid (c := cert_68279) (by decide)
theorem prime_68281 : Nat.Prime 68281 := prime_of_valid (c := cert_68281) (by decide)
theorem prime_68311 : Nat.Prime 68311 := prime_of_valid (c := cert_68311) (by decide)
theorem prime_68329 : Nat.Prime 68329 := prime_of_valid (c := cert_68329) (by decide)
theorem prime_68351 : Nat.Prime 68351 := prime_of_valid (c := cert_68351) (by decide)
theorem prime_68399 : Nat.Prime 68399 := prime_of_valid (c := cert_68399) (by decide)
theorem prime_68437 : Nat.Prime 68437 := prime_of_valid (c := cert_68437) (by decide)
theorem prime_68447 : Nat.Prime 68447 := prime_of_valid (c := cert_68447) (by decide)
theorem prime_68449 : Nat.Prime 68449 := prime_of_valid (c := cert_68449) (by decide)
theorem prime_68477 : Nat.Prime 68477 := prime_of_valid (c := cert_68477) (by decide)
theorem prime_68483 : Nat.Prime 68483 := prime_of_valid (c := cert_68483) (by decide)
theorem prime_68489 : Nat.Prime 68489 := prime_of_valid (c := cert_68489) (by decide)
theorem prime_68491 : Nat.Prime 68491 := prime_of_valid (c := cert_68491) (by decide)
theorem prime_68501 : Nat.Prime 68501 := prime_of_valid (c := cert_68501) (by decide)
theorem prime_68507 : Nat.Prime 68507 := prime_of_valid (c := cert_68507) (by decide)
theorem prime_68521 : Nat.Prime 68521 := prime_of_valid (c := cert_68521) (by decide)
theorem prime_68539 : Nat.Prime 68539 := prime_of_valid (c := cert_68539) (by decide)
theorem prime_68543 : Nat.Prime 68543 := prime_of_valid (c := cert_68543) (by decide)
theorem prime_68581 : Nat.Prime 68581 := prime_of_valid (c := cert_68581) (by decide)
theorem prime_68597 : Nat.Prime 68597 := prime_of_valid (c := cert_68597) (by decide)
theorem prime_68611 : Nat.Prime 68611 := prime_of_valid (c := cert_68611) (by decide)
theorem prime_68633 : Nat.Prime 68633 := prime_of_valid (c := cert_68633) (by decide)
theorem prime_68639 : Nat.Prime 68639 := prime_of_valid (c := cert_68639) (by decide)
theorem prime_68659 : Nat.Prime 68659 := prime_of_valid (c := cert_68659) (by decide)
theorem prime_68669 : Nat.Prime 68669 := prime_of_valid (c := cert_68669) (by decide)
theorem prime_68683 : Nat.Prime 68683 := prime_of_valid (c := cert_68683) (by decide)
theorem prime_68687 : Nat.Prime 68687 := prime_of_valid (c := cert_68687) (by decide)
theorem prime_68699 : Nat.Prime 68699 := prime_of_valid (c := cert_68699) (by decide)
theorem prime_68711 : Nat.Prime 68711 := prime_of_valid (c := cert_68711) (by decide)
theorem prime_68713 : Nat.Prime 68713 := prime_of_valid (c := cert_68713) (by decide)
theorem prime_68729 : Nat.Prime 68729 := prime_of_valid (c := cert_68729) (by decide)
theorem prime_68737 : Nat.Prime 68737 := prime_of_valid (c := cert_68737) (by decide)
theorem prime_68743 : Nat.Prime 68743 := prime_of_valid (c := cert_68743) (by decide)
theorem prime_68767 : Nat.Prime 68767 := prime_of_valid (c := cert_68767) (by decide)
theorem prime_68771 : Nat.Prime 68771 := prime_of_valid (c := cert_68771) (by decide)
theorem prime_68777 : Nat.Prime 68777 := prime_of_valid (c := cert_68777) (by decide)
theorem prime_68791 : Nat.Prime 68791 := prime_of_valid (c := cert_68791) (by decide)
theorem prime_68813 : Nat.Prime 68813 := prime_of_valid (c := cert_68813) (by decide)
theorem prime_68819 : Nat.Prime 68819 := prime_of_valid (c := cert_68819) (by decide)
theorem prime_68821 : Nat.Prime 68821 := prime_of_valid (c := cert_68821) (by decide)
theorem prime_68879 : Nat.Prime 68879 := prime_of_valid (c := cert_68879) (by decide)
theorem prime_68891 : Nat.Prime 68891 := prime_of_valid (c := cert_68891) (by decide)
theorem prime_68897 : Nat.Prime 68897 := prime_of_valid (c := cert_68897) (by decide)
theorem prime_68899 : Nat.Prime 68899 := prime_of_valid (c := cert_68899) (by decide)
theorem prime_68903 : Nat.Prime 68903 := prime_of_valid (c := cert_68903) (by decide)
theorem prime_68909 : Nat.Prime 68909 := prime_of_valid (c := cert_68909) (by decide)
theorem prime_68917 : Nat.Prime 68917 := prime_of_valid (c := cert_68917) (by decide)
theorem prime_68947 : Nat.Prime 68947 := prime_of_valid (c := cert_68947) (by decide)
theorem prime_68963 : Nat.Prime 68963 := prime_of_valid (c := cert_68963) (by decide)
theorem prime_69001 : Nat.Prime 69001 := prime_of_valid (c := cert_69001) (by decide)
theorem prime_69011 : Nat.Prime 69011 := prime_of_valid (c := cert_69011) (by decide)
theorem prime_69019 : Nat.Prime 69019 := prime_of_valid (c := cert_69019) (by decide)
theorem prime_69029 : Nat.Prime 69029 := prime_of_valid (c := cert_69029) (by decide)
theorem prime_69031 : Nat.Prime 69031 := prime_of_valid (c := cert_69031) (by decide)
theorem prime_69061 : Nat.Prime 69061 := prime_of_valid (c := cert_69061) (by decide)
theorem prime_69073 : Nat.Prime 69073 := prime_of_valid (c := cert_69073) (by decide)
theorem prime_69109 : Nat.Prime 69109 := prime_of_valid (c := cert_69109) (by decide)
theorem prime_69119 : Nat.Prime 69119 := prime_of_valid (c := cert_69119) (by decide)
theorem prime_69127 : Nat.Prime 69127 := prime_of_valid (c := cert_69127) (by decide)
theorem prime_69143 : Nat.Prime 69143 := prime_of_valid (c := cert_69143) (by decide)
theorem prime_69149 : Nat.Prime 69149 := prime_of_valid (c := cert_69149) (by decide)
theorem prime_69151 : Nat.Prime 69151 := prime_of_valid (c := cert_69151) (by decide)
theorem prime_69163 : Nat.Prime 69163 := prime_of_valid (c := cert_69163) (by decide)
theorem prime_69191 : Nat.Prime 69191 := prime_of_valid (c := cert_69191) (by decide)
theorem prime_69193 : Nat.Prime 69193 := prime_of_valid (c := cert_69193) (by decide)
theorem prime_69197 : Nat.Prime 69197 := prime_of_valid (c := cert_69197) (by decide)
theorem prime_69221 : Nat.Prime 69221 := prime_of_valid (c := cert_69221) (by decide)
theorem prime_69233 : Nat.Prime 69233 := prime_of_valid (c := cert_69233) (by decide)
theorem prime_69239 : Nat.Prime 69239 := prime_of_valid (c := cert_69239) (by decide)
theorem prime_69247 : Nat.Prime 69247 := prime_of_valid (c := cert_69247) (by decide)
theorem prime_69257 : Nat.Prime 69257 := prime_of_valid (c := cert_69257) (by decide)
theorem prime_69259 : Nat.Prime 69259 := prime_of_valid (c := cert_69259) (by decide)
theorem prime_69263 : Nat.Prime 69263 := prime_of_valid (c := cert_69263) (by decide)
theorem prime_69313 : Nat.Prime 69313 := prime_of_valid (c := cert_69313) (by decide)
theorem prime_69317 : Nat.Prime 69317 := prime_of_valid (c := cert_69317) (by decide)
theorem prime_69337 : Nat.Prime 69337 := prime_of_valid (c := cert_69337) (by decide)
theorem prime_69341 : Nat.Prime 69341 := prime_of_valid (c := cert_69341) (by decide)
theorem prime_69371 : Nat.Prime 69371 := prime_of_valid (c := cert_69371) (by decide)
theorem prime_69379 : Nat.Prime 69379 := prime_of_valid (c := cert_69379) (by decide)
theorem prime_69383 : Nat.Prime 69383 := prime_of_valid (c := cert_69383) (by decide)
theorem prime_69389 : Nat.Prime 69389 := prime_of_valid (c := cert_69389) (by decide)
theorem prime_69401 : Nat.Prime 69401 := prime_of_valid (c := cert_69401) (by decide)
theorem prime_69403 : Nat.Prime 69403 := prime_of_valid (c := cert_69403) (by decide)
theorem prime_69427 : Nat.Prime 69427 := prime_of_valid (c := cert_69427) (by decide)
theorem prime_69431 : Nat.Prime 69431 := prime_of_valid (c := cert_69431) (by decide)
theorem prime_69439 : Nat.Prime 69439 := prime_of_valid (c := cert_69439) (by decide)
theorem prime_69457 : Nat.Prime 69457 := prime_of_valid (c := cert_69457) (by decide)
theorem prime_69463 : Nat.Prime 69463 := prime_of_valid (c := cert_69463) (by decide)
theorem prime_69467 : Nat.Prime 69467 := prime_of_valid (c := cert_69467) (by decide)
theorem prime_69473 : Nat.Prime 69473 := prime_of_valid (c := cert_69473) (by decide)
theorem prime_69481 : Nat.Prime 69481 := prime_of_valid (c := cert_69481) (by decide)
theorem prime_69491 : Nat.Prime 69491 := prime_of_valid (c := cert_69491) (by decide)
theorem prime_69497 : Nat.Prime 69497 := prime_of_valid (c := cert_69497) (by decide)
theorem prime_69499 : Nat.Prime 69499 := prime_of_valid (c := cert_69499) (by decide)
theorem prime_69539 : Nat.Prime 69539 := prime_of_valid (c := cert_69539) (by decide)
theorem prime_69557 : Nat.Prime 69557 := prime_of_valid (c := cert_69557) (by decide)
theorem prime_69593 : Nat.Prime 69593 := prime_of_valid (c := cert_69593) (by decide)
theorem prime_69623 : Nat.Prime 69623 := prime_of_valid (c := cert_69623) (by decide)
theorem prime_69661 : Nat.Prime 69661 := prime_of_valid (c := cert_69661) (by decide)
theorem prime_69677 : Nat.Prime 69677 := prime_of_valid (c := cert_69677) (by decide)
theorem prime_69691 : Nat.Prime 69691 := prime_of_valid (c := cert_69691) (by decide)
theorem prime_69697 : Nat.Prime 69697 := prime_of_valid (c := cert_69697) (by decide)
theorem prime_69709 : Nat.Prime 69709 := prime_of_valid (c := cert_69709) (by decide)
theorem prime_69737 : Nat.Prime 69737 := prime_of_valid (c := cert_69737) (by decide)
theorem prime_69761 : Nat.Prime 69761 := prime_of_valid (c := cert_69761) (by decide)
theorem prime_69763 : Nat.Prime 69763 := prime_of_valid (c := cert_69763) (by decide)
theorem prime_69767 : Nat.Prime 69767 := prime_of_valid (c := cert_69767) (by decide)
theorem prime_69779 : Nat.Prime 69779 := prime_of_valid (c := cert_69779) (by decide)
theorem prime_69809 : Nat.Prime 69809 := prime_of_valid (c := cert_69809) (by decide)
theorem prime_69821 : Nat.Prime 69821 := prime_of_valid (c := cert_69821) (by decide)
theorem prime_69829 : Nat.Prime 69829 := prime_of_valid (c := cert_69829) (by decide)
theorem prime_69833 : Nat.Prime 69833 := prime_of_valid (c := cert_69833) (by decide)
theorem prime_69847 : Nat.Prime 69847 := prime_of_valid (c := cert_69847) (by decide)
theorem prime_69859 : Nat.Prime 69859 := prime_of_valid (c := cert_69859) (by decide)
theorem prime_69899 : Nat.Prime 69899 := prime_of_valid (c := cert_69899) (by decide)
theorem prime_69911 : Nat.Prime 69911 := prime_of_valid (c := cert_69911) (by decide)
theorem prime_69929 : Nat.Prime 69929 := prime_of_valid (c := cert_69929) (by decide)
theorem prime_69931 : Nat.Prime 69931 := prime_of_valid (c := cert_69931) (by decide)
theorem prime_69941 : Nat.Prime 69941 := prime_of_valid (c := cert_69941) (by decide)
theorem prime_69959 : Nat.Prime 69959 := prime_of_valid (c := cert_69959) (by decide)
theorem prime_69991 : Nat.Prime 69991 := prime_of_valid (c := cert_69991) (by decide)
theorem prime_69997 : Nat.Prime 69997 := prime_of_valid (c := cert_69997) (by decide)
theorem prime_70001 : Nat.Prime 70001 := prime_of_valid (c := cert_70001) (by decide)
theorem prime_70003 : Nat.Prime 70003 := prime_of_valid (c := cert_70003) (by decide)
theorem prime_70009 : Nat.Prime 70009 := prime_of_valid (c := cert_70009) (by decide)
theorem prime_70019 : Nat.Prime 70019 := prime_of_valid (c := cert_70019) (by decide)
theorem prime_70039 : Nat.Prime 70039 := prime_of_valid (c := cert_70039) (by decide)
theorem prime_70051 : Nat.Prime 70051 := prime_of_valid (c := cert_70051) (by decide)
theorem prime_70061 : Nat.Prime 70061 := prime_of_valid (c := cert_70061) (by decide)
theorem prime_70079 : Nat.Prime 70079 := prime_of_valid (c := cert_70079) (by decide)
theorem prime_70099 : Nat.Prime 70099 := prime_of_valid (c := cert_70099) (by decide)
theorem prime_70121 : Nat.Prime 70121 := prime_of_valid (c := cert_70121) (by decide)
theorem prime_70123 : Nat.Prime 70123 := prime_of_valid (c := cert_70123) (by decide)
theorem prime_70139 : Nat.Prime 70139 := prime_of_valid (c := cert_70139) (by decide)
theorem prime_70141 : Nat.Prime 70141 := prime_of_valid (c := cert_70141) (by decide)
theorem prime_70157 : Nat.Prime 70157 := prime_of_valid (c := cert_70157) (by decide)
theorem prime_70163 : Nat.Prime 70163 := prime_of_valid (c := cert_70163) (by decide)
theorem prime_70177 : Nat.Prime 70177 := prime_of_valid (c := cert_70177) (by decide)
theorem prime_70181 : Nat.Prime 70181 := prime_of_valid (c := cert_70181) (by decide)
theorem prime_70199 : Nat.Prime 70199 := prime_of_valid (c := cert_70199) (by decide)
theorem prime_70201 : Nat.Prime 70201 := prime_of_valid (c := cert_70201) (by decide)
theorem prime_70207 : Nat.Prime 70207 := prime_of_valid (c := cert_70207) (by decide)
theorem prime_70223 : Nat.Prime 70223 := prime_of_valid (c := cert_70223) (by decide)
theorem prime_70229 : Nat.Prime 70229 := prime_of_valid (c := cert_70229) (by decide)
theorem prime_70237 : Nat.Prime 70237 := prime_of_valid (c := cert_70237) (by decide)
theorem prime_70241 : Nat.Prime 70241 := prime_of_valid (c := cert_70241) (by decide)
theorem prime_70249 : Nat.Prime 70249 := prime_of_valid (c := cert_70249) (by decide)
theorem prime_70271 : Nat.Prime 70271 := prime_of_valid (c := cert_70271) (by decide)
theorem prime_70289 : Nat.Prime 70289 := prime_of_valid (c := cert_70289) (by decide)
theorem prime_70297 : Nat.Prime 70297 := prime_of_valid (c := cert_70297) (by decide)
theorem prime_70309 : Nat.Prime 70309 := prime_of_valid (c := cert_70309) (by decide)
theorem prime_70313 : Nat.Prime 70313 := prime_of_valid (c := cert_70313) (by decide)
theorem prime_70321 : Nat.Prime 70321 := prime_of_valid (c := cert_70321) (by decide)
theorem prime_70373 : Nat.Prime 70373 := prime_of_valid (c := cert_70373) (by decide)
theorem prime_70379 : Nat.Prime 70379 := prime_of_valid (c := cert_70379) (by decide)
theorem prime_70381 : Nat.Prime 70381 := prime_of_valid (c := cert_70381) (by decide)
theorem prime_70393 : Nat.Prime 70393 := prime_of_valid (c := cert_70393) (by decide)
theorem prime_70423 : Nat.Prime 70423 := prime_of_valid (c := cert_70423) (by decide)
theorem prime_70429 : Nat.Prime 70429 := prime_of_valid (c := cert_70429) (by decide)
theorem prime_70439 : Nat.Prime 70439 := prime_of_valid (c := cert_70439) (by decide)
theorem prime_70451 : Nat.Prime 70451 := prime_of_valid (c := cert_70451) (by decide)
theorem prime_70457 : Nat.Prime 70457 := prime_of_valid (c := cert_70457) (by decide)
theorem prime_70459 : Nat.Prime 70459 := prime_of_valid (c := cert_70459) (by decide)
theorem prime_70481 : Nat.Prime 70481 := prime_of_valid (c := cert_70481) (by decide)
theorem prime_70487 : Nat.Prime 70487 := prime_of_valid (c := cert_70487) (by decide)
theorem prime_70489 : Nat.Prime 70489 := prime_of_valid (c := cert_70489) (by decide)
theorem prime_70507 : Nat.Prime 70507 := prime_of_valid (c := cert_70507) (by decide)
theorem prime_70529 : Nat.Prime 70529 := prime_of_valid (c := cert_70529) (by decide)
theorem prime_70549 : Nat.Prime 70549 := prime_of_valid (c := cert_70549) (by decide)
theorem prime_70571 : Nat.Prime 70571 := prime_of_valid (c := cert_70571) (by decide)
theorem prime_70573 : Nat.Prime 70573 := prime_of_valid (c := cert_70573) (by decide)
theorem prime_70583 : Nat.Prime 70583 := prime_of_valid (c := cert_70583) (by decide)
theorem prime_70589 : Nat.Prime 70589 := prime_of_valid (c := cert_70589) (by decide)
theorem prime_70619 : Nat.Prime 70619 := prime_of_valid (c := cert_70619) (by decide)
theorem prime_70621 : Nat.Prime 70621 := prime_of_valid (c := cert_70621) (by decide)
theorem prime_70627 : Nat.Prime 70627 := prime_of_valid (c := cert_70627) (by decide)
theorem prime_70639 : Nat.Prime 70639 := prime_of_valid (c := cert_70639) (by decide)
theorem prime_70663 : Nat.Prime 70663 := prime_of_valid (c := cert_70663) (by decide)
theorem prime_70667 : Nat.Prime 70667 := prime_of_valid (c := cert_70667) (by decide)
theorem prime_70709 : Nat.Prime 70709 := prime_of_valid (c := cert_70709) (by decide)
theorem prime_70717 : Nat.Prime 70717 := prime_of_valid (c := cert_70717) (by decide)
theorem prime_70729 : Nat.Prime 70729 := prime_of_valid (c := cert_70729) (by decide)
theorem prime_70753 : Nat.Prime 70753 := prime_of_valid (c := cert_70753) (by decide)
theorem prime_70769 : Nat.Prime 70769 := prime_of_valid (c := cert_70769) (by decide)
theorem prime_70783 : Nat.Prime 70783 := prime_of_valid (c := cert_70783) (by decide)
theorem prime_70793 : Nat.Prime 70793 := prime_of_valid (c := cert_70793) (by decide)
theorem prime_70841 : Nat.Prime 70841 := prime_of_valid (c := cert_70841) (by decide)
theorem prime_70843 : Nat.Prime 70843 := prime_of_valid (c := cert_70843) (by decide)
theorem prime_70849 : Nat.Prime 70849 := prime_of_valid (c := cert_70849) (by decide)
theorem prime_70853 : Nat.Prime 70853 := prime_of_valid (c := cert_70853) (by decide)
theorem prime_70867 : Nat.Prime 70867 := prime_of_valid (c := cert_70867) (by decide)
theorem prime_70877 : Nat.Prime 70877 := prime_of_valid (c := cert_70877) (by decide)
theorem prime_70879 : Nat.Prime 70879 := prime_of_valid (c := cert_70879) (by decide)
theorem prime_70891 : Nat.Prime 70891 := prime_of_valid (c := cert_70891) (by decide)
theorem prime_70901 : Nat.Prime 70901 := prime_of_valid (c := cert_70901) (by decide)
theorem prime_70919 : Nat.Prime 70919 := prime_of_valid (c := cert_70919) (by decide)
theorem prime_70937 : Nat.Prime 70937 := prime_of_valid (c := cert_70937) (by decide)
theorem prime_70949 : Nat.Prime 70949 := prime_of_valid (c := cert_70949) (by decide)
theorem prime_70951 : Nat.Prime 70951 := prime_of_valid (c := cert_70951) (by decide)
theorem prime_70957 : Nat.Prime 70957 := prime_of_valid (c := cert_70957) (by decide)
theorem prime_70969 : Nat.Prime 70969 := prime_of_valid (c := cert_70969) (by decide)
theorem prime_70979 : Nat.Prime 70979 := prime_of_valid (c := cert_70979) (by decide)
theorem prime_70981 : Nat.Prime 70981 := prime_of_valid (c := cert_70981) (by decide)
theorem prime_70991 : Nat.Prime 70991 := prime_of_valid (c := cert_70991) (by decide)
theorem prime_70999 : Nat.Prime 70999 := prime_of_valid (c := cert_70999) (by decide)
theorem prime_71023 : Nat.Prime 71023 := prime_of_valid (c := cert_71023) (by decide)
theorem prime_71039 : Nat.Prime 71039 := prime_of_valid (c := cert_71039) (by decide)
theorem prime_71059 : Nat.Prime 71059 := prime_of_valid (c := cert_71059) (by decide)
theorem prime_71069 : Nat.Prime 71069 := prime_of_valid (c := cert_71069) (by decide)
theorem prime_71089 : Nat.Prime 71089 := prime_of_valid (c := cert_71089) (by decide)
theorem prime_71119 : Nat.Prime 71119 := prime_of_valid (c := cert_71119) (by decide)
theorem prime_71129 : Nat.Prime 71129 := prime_of_valid (c := cert_71129) (by decide)
theorem prime_71143 : Nat.Prime 71143 := prime_of_valid (c := cert_71143) (by decide)
theorem prime_71147 : Nat.Prime 71147 := prime_of_valid (c := cert_71147) (by decide)
theorem prime_71153 : Nat.Prime 71153 := prime_of_valid (c := cert_71153) (by decide)
theorem prime_71161 : Nat.Prime 71161 := prime_of_valid (c := cert_71161) (by decide)
theorem prime_71167 : Nat.Prime 71167 := prime_of_valid (c := cert_71167) (by decide)
theorem prime_71171 : Nat.Prime 71171 := prime_of_valid (c := cert_71171) (by decide)
theorem prime_71191 : Nat.Prime 71191 := prime_of_valid (c := cert_71191) (by decide)
theorem prime_71209 : Nat.Prime 71209 := prime_of_valid (c := cert_71209) (by decide)
theorem prime_71233 : Nat.Prime 71233 := prime_of_valid (c := cert_71233) (by decide)
theorem prime_71237 : Nat.Prime 71237 := prime_of_valid (c := cert_71237) (by decide)
theorem prime_71249 : Nat.Prime 71249 := prime_of_valid (c := cert_71249) (by decide)
theorem prime_71257 : Nat.Prime 71257 := prime_of_valid (c := cert_71257) (by decide)
theorem prime_71261 : Nat.Prime 71261 := prime_of_valid (c := cert_71261) (by decide)
theorem prime_71263 : Nat.Prime 71263 := prime_of_valid (c := cert_71263) (by decide)
theorem prime_71287 : Nat.Prime 71287 := prime_of_valid (c := cert_71287) (by decide)
theorem prime_71317 : Nat.Prime 71317 := prime_of_valid (c := cert_71317) (by decide)
theorem prime_71327 : Nat.Prime 71327 := prime_of_valid (c := cert_71327) (by decide)
theorem prime_71329 : Nat.Prime 71329 := prime_of_valid (c := cert_71329) (by decide)
theorem prime_71333 : Nat.Prime 71333 := prime_of_valid (c := cert_71333) (by decide)
theorem prime_71339 : Nat.Prime 71339 := prime_of_valid (c := cert_71339) (by decide)
theorem prime_71341 : Nat.Prime 71341 := prime_of_valid (c := cert_71341) (by decide)
theorem prime_71347 : Nat.Prime 71347 := prime_of_valid (c := cert_71347) (by decide)
theorem prime_71353 : Nat.Prime 71353 := prime_of_valid (c := cert_71353) (by decide)
theorem prime_71359 : Nat.Prime 71359 := prime_of_valid (c := cert_71359) (by decide)
theorem prime_71363 : Nat.Prime 71363 := prime_of_valid (c := cert_71363) (by decide)
theorem prime_71387 : Nat.Prime 71387 := prime_of_valid (c := cert_71387) (by decide)
theorem prime_71389 : Nat.Prime 71389 := prime_of_valid (c := cert_71389) (by decide)
theorem prime_71399 : Nat.Prime 71399 := prime_of_valid (c := cert_71399) (by decide)
theorem prime_71411 : Nat.Prime 71411 := prime_of_valid (c := cert_71411) (by decide)
theorem prime_71419 : Nat.Prime 71419 := prime_of_valid (c := cert_71419) (by decide)
theorem prime_71453 : Nat.Prime 71453 := prime_of_valid (c := cert_71453) (by decide)
theorem prime_71471 : Nat.Prime 71471 := prime_of_valid (c := cert_71471) (by decide)
theorem prime_71479 : Nat.Prime 71479 := prime_of_valid (c := cert_71479) (by decide)
theorem prime_71483 : Nat.Prime 71483 := prime_of_valid (c := cert_71483) (by decide)
theorem prime_71503 : Nat.Prime 71503 := prime_of_valid (c := cert_71503) (by decide)
theorem prime_71537 : Nat.Prime 71537 := prime_of_valid (c := cert_71537) (by decide)
theorem prime_71549 : Nat.Prime 71549 := prime_of_valid (c := cert_71549) (by decide)
theorem prime_71551 : Nat.Prime 71551 := prime_of_valid (c := cert_71551) (by decide)
theorem prime_71569 : Nat.Prime 71569 := prime_of_valid (c := cert_71569) (by decide)
theorem prime_71593 : Nat.Prime 71593 := prime_of_valid (c := cert_71593) (by decide)
theorem prime_71597 : Nat.Prime 71597 := prime_of_valid (c := cert_71597) (by decide)
theorem prime_71633 : Nat.Prime 71633 := prime_of_valid (c := cert_71633) (by decide)
theorem prime_71647 : Nat.Prime 71647 := prime_of_valid (c := cert_71647) (by decide)
theorem prime_71663 : Nat.Prime 71663 := prime_of_valid (c := cert_71663) (by decide)
theorem prime_71671 : Nat.Prime 71671 := prime_of_valid (c := cert_71671) (by decide)
theorem prime_71693 : Nat.Prime 71693 := prime_of_valid (c := cert_71693) (by decide)
theorem prime_71707 : Nat.Prime 71707 := prime_of_valid (c := cert_71707) (by decide)
theorem prime_71711 : Nat.Prime 71711 := prime_of_valid (c := cert_71711) (by decide)
theorem prime_71713 : Nat.Prime 71713 := prime_of_valid (c := cert_71713) (by decide)
theorem prime_71741 : Nat.Prime 71741 := prime_of_valid (c := cert_71741) (by decide)
theorem prime_71761 : Nat.Prime 71761 := prime_of_valid (c := cert_71761) (by decide)
theorem prime_71777 : Nat.Prime 71777 := prime_of_valid (c := cert_71777) (by decide)
theorem prime_71789 : Nat.Prime 71789 := prime_of_valid (c := cert_71789) (by decide)
theorem prime_71807 : Nat.Prime 71807 := prime_of_valid (c := cert_71807) (by decide)
theorem prime_71809 : Nat.Prime 71809 := prime_of_valid (c := cert_71809) (by decide)
theorem prime_71821 : Nat.Prime 71821 := prime_of_valid (c := cert_71821) (by decide)
theorem prime_71837 : Nat.Prime 71837 := prime_of_valid (c := cert_71837) (by decide)
theorem prime_71843 : Nat.Prime 71843 := prime_of_valid (c := cert_71843) (by decide)
theorem prime_71849 : Nat.Prime 71849 := prime_of_valid (c := cert_71849) (by decide)
theorem prime_71861 : Nat.Prime 71861 := prime_of_valid (c := cert_71861) (by decide)
theorem prime_71867 : Nat.Prime 71867 := prime_of_valid (c := cert_71867) (by decide)
theorem prime_71879 : Nat.Prime 71879 := prime_of_valid (c := cert_71879) (by decide)
theorem prime_71881 : Nat.Prime 71881 := prime_of_valid (c := cert_71881) (by decide)
theorem prime_71887 : Nat.Prime 71887 := prime_of_valid (c := cert_71887) (by decide)
theorem prime_71899 : Nat.Prime 71899 := prime_of_valid (c := cert_71899) (by decide)
theorem prime_71909 : Nat.Prime 71909 := prime_of_valid (c := cert_71909) (by decide)
theorem prime_71917 : Nat.Prime 71917 := prime_of_valid (c := cert_71917) (by decide)
theorem prime_71933 : Nat.Prime 71933 := prime_of_valid (c := cert_71933) (by decide)
theorem prime_71941 : Nat.Prime 71941 := prime_of_valid (c := cert_71941) (by decide)
theorem prime_71947 : Nat.Prime 71947 := prime_of_valid (c := cert_71947) (by decide)
theorem prime_71971 : Nat.Prime 71971 := prime_of_valid (c := cert_71971) (by decide)
theorem prime_71983 : Nat.Prime 71983 := prime_of_valid (c := cert_71983) (by decide)
theorem prime_71987 : Nat.Prime 71987 := prime_of_valid (c := cert_71987) (by decide)
theorem prime_71993 : Nat.Prime 71993 := prime_of_valid (c := cert_71993) (by decide)
theorem prime_71999 : Nat.Prime 71999 := prime_of_valid (c := cert_71999) (by decide)
theorem prime_72019 : Nat.Prime 72019 := prime_of_valid (c := cert_72019) (by decide)
theorem prime_72047 : Nat.Prime 72047 := prime_of_valid (c := cert_72047) (by decide)
theorem prime_72053 : Nat.Prime 72053 := prime_of_valid (c := cert_72053) (by decide)
theorem prime_72073 : Nat.Prime 72073 := prime_of_valid (c := cert_72073) (by decide)
theorem prime_72089 : Nat.Prime 72089 := prime_of_valid (c := cert_72089) (by decide)
theorem prime_72101 : Nat.Prime 72101 := prime_of_valid (c := cert_72101) (by decide)
theorem prime_72103 : Nat.Prime 72103 := prime_of_valid (c := cert_72103) (by decide)
theorem prime_72109 : Nat.Prime 72109 := prime_of_valid (c := cert_72109) (by decide)
theorem prime_72161 : Nat.Prime 72161 := prime_of_valid (c := cert_72161) (by decide)
theorem prime_72167 : Nat.Prime 72167 := prime_of_valid (c := cert_72167) (by decide)
theorem prime_72169 : Nat.Prime 72169 := prime_of_valid (c := cert_72169) (by decide)
theorem prime_72211 : Nat.Prime 72211 := prime_of_valid (c := cert_72211) (by decide)
theorem prime_72221 : Nat.Prime 72221 := prime_of_valid (c := cert_72221) (by decide)
theorem prime_72223 : Nat.Prime 72223 := prime_of_valid (c := cert_72223) (by decide)
theorem prime_72227 : Nat.Prime 72227 := prime_of_valid (c := cert_72227) (by decide)
theorem prime_72229 : Nat.Prime 72229 := prime_of_valid (c := cert_72229) (by decide)
theorem prime_72251 : Nat.Prime 72251 := prime_of_valid (c := cert_72251) (by decide)
theorem prime_72269 : Nat.Prime 72269 := prime_of_valid (c := cert_72269) (by decide)
theorem prime_72271 : Nat.Prime 72271 := prime_of_valid (c := cert_72271) (by decide)
theorem prime_72277 : Nat.Prime 72277 := prime_of_valid (c := cert_72277) (by decide)
theorem prime_72287 : Nat.Prime 72287 := prime_of_valid (c := cert_72287) (by decide)
theorem prime_72307 : Nat.Prime 72307 := prime_of_valid (c := cert_72307) (by decide)
theorem prime_72313 : Nat.Prime 72313 := prime_of_valid (c := cert_72313) (by decide)
theorem prime_72337 : Nat.Prime 72337 := prime_of_valid (c := cert_72337) (by decide)
theorem prime_72341 : Nat.Prime 72341 := prime_of_valid (c := cert_72341) (by decide)
theorem prime_72353 : Nat.Prime 72353 := prime_of_valid (c := cert_72353) (by decide)
theorem prime_72367 : Nat.Prime 72367 := prime_of_valid (c := cert_72367) (by decide)
theorem prime_72379 : Nat.Prime 72379 := prime_of_valid (c := cert_72379) (by decide)
theorem prime_72383 : Nat.Prime 72383 := prime_of_valid (c := cert_72383) (by decide)
theorem prime_72421 : Nat.Prime 72421 := prime_of_valid (c := cert_72421) (by decide)
theorem prime_72431 : Nat.Prime 72431 := prime_of_valid (c := cert_72431) (by decide)
theorem prime_72467 : Nat.Prime 72467 := prime_of_valid (c := cert_72467) (by decide)
theorem prime_72469 : Nat.Prime 72469 := prime_of_valid (c := cert_72469) (by decide)
theorem prime_72481 : Nat.Prime 72481 := prime_of_valid (c := cert_72481) (by decide)
theorem prime_72493 : Nat.Prime 72493 := prime_of_valid (c := cert_72493) (by decide)
theorem prime_72497 : Nat.Prime 72497 := prime_of_valid (c := cert_72497) (by decide)
theorem prime_72503 : Nat.Prime 72503 := prime_of_valid (c := cert_72503) (by decide)
theorem prime_72533 : Nat.Prime 72533 := prime_of_valid (c := cert_72533) (by decide)
theorem prime_72547 : Nat.Prime 72547 := prime_of_valid (c := cert_72547) (by decide)
theorem prime_72551 : Nat.Prime 72551 := prime_of_valid (c := cert_72551) (by decide)
theorem prime_72559 : Nat.Prime 72559 := prime_of_valid (c := cert_72559) (by decide)
theorem prime_72577 : Nat.Prime 72577 := prime_of_valid (c := cert_72577) (by decide)
theorem prime_72613 : Nat.Prime 72613 := prime_of_valid (c := cert_72613) (by decide)
theorem prime_72617 : Nat.Prime 72617 := prime_of_valid (c := cert_72617) (by decide)
theorem prime_72623 : Nat.Prime 72623 := prime_of_valid (c := cert_72623) (by decide)
theorem prime_72643 : Nat.Prime 72643 := prime_of_valid (c := cert_72643) (by decide)
theorem prime_72647 : Nat.Prime 72647 := prime_of_valid (c := cert_72647) (by decide)
theorem prime_72649 : Nat.Prime 72649 := prime_of_valid (c := cert_72649) (by decide)
theorem prime_72671 : Nat.Prime 72671 := prime_of_valid (c := cert_72671) (by decide)
theorem prime_72673 : Nat.Prime 72673 := prime_of_valid (c := cert_72673) (by decide)
theorem prime_72679 : Nat.Prime 72679 := prime_of_valid (c := cert_72679) (by decide)
theorem prime_72689 : Nat.Prime 72689 := prime_of_valid (c := cert_72689) (by decide)
theorem prime_72701 : Nat.Prime 72701 := prime_of_valid (c := cert_72701) (by decide)
theorem prime_72707 : Nat.Prime 72707 := prime_of_valid (c := cert_72707) (by decide)
theorem prime_72719 : Nat.Prime 72719 := prime_of_valid (c := cert_72719) (by decide)
theorem prime_72727 : Nat.Prime 72727 := prime_of_valid (c := cert_72727) (by decide)
theorem prime_72733 : Nat.Prime 72733 := prime_of_valid (c := cert_72733) (by decide)
theorem prime_72763 : Nat.Prime 72763 := prime_of_valid (c := cert_72763) (by decide)
theorem prime_72767 : Nat.Prime 72767 := prime_of_valid (c := cert_72767) (by decide)
theorem prime_72797 : Nat.Prime 72797 := prime_of_valid (c := cert_72797) (by decide)
theorem prime_72817 : Nat.Prime 72817 := prime_of_valid (c := cert_72817) (by decide)
theorem prime_72823 : Nat.Prime 72823 := prime_of_valid (c := cert_72823) (by decide)
theorem prime_72859 : Nat.Prime 72859 := prime_of_valid (c := cert_72859) (by decide)
theorem prime_72871 : Nat.Prime 72871 := prime_of_valid (c := cert_72871) (by decide)
theorem prime_72883 : Nat.Prime 72883 := prime_of_valid (c := cert_72883) (by decide)
theorem prime_72889 : Nat.Prime 72889 := prime_of_valid (c := cert_72889) (by decide)
theorem prime_72893 : Nat.Prime 72893 := prime_of_valid (c := cert_72893) (by decide)
theorem prime_72901 : Nat.Prime 72901 := prime_of_valid (c := cert_72901) (by decide)
theorem prime_72907 : Nat.Prime 72907 := prime_of_valid (c := cert_72907) (by decide)
theorem prime_72911 : Nat.Prime 72911 := prime_of_valid (c := cert_72911) (by decide)
theorem prime_72931 : Nat.Prime 72931 := prime_of_valid (c := cert_72931) (by decide)
theorem prime_72937 : Nat.Prime 72937 := prime_of_valid (c := cert_72937) (by decide)
theorem prime_72949 : Nat.Prime 72949 := prime_of_valid (c := cert_72949) (by decide)
theorem prime_72953 : Nat.Prime 72953 := prime_of_valid (c := cert_72953) (by decide)
theorem prime_72959 : Nat.Prime 72959 := prime_of_valid (c := cert_72959) (by decide)
theorem prime_72973 : Nat.Prime 72973 := prime_of_valid (c := cert_72973) (by decide)
theorem prime_72997 : Nat.Prime 72997 := prime_of_valid (c := cert_72997) (by decide)
theorem prime_73013 : Nat.Prime 73013 := prime_of_valid (c := cert_73013) (by decide)
theorem prime_73019 : Nat.Prime 73019 := prime_of_valid (c := cert_73019) (by decide)
theorem prime_73037 : Nat.Prime 73037 := prime_of_valid (c := cert_73037) (by decide)
theorem prime_73039 : Nat.Prime 73039 := prime_of_valid (c := cert_73039) (by decide)
theorem prime_73043 : Nat.Prime 73043 := prime_of_valid (c := cert_73043) (by decide)
theorem prime_73061 : Nat.Prime 73061 := prime_of_valid (c := cert_73061) (by decide)
theorem prime_73063 : Nat.Prime 73063 := prime_of_valid (c := cert_73063) (by decide)
theorem prime_73079 : Nat.Prime 73079 := prime_of_valid (c := cert_73079) (by decide)
theorem prime_73127 : Nat.Prime 73127 := prime_of_valid (c := cert_73127) (by decide)
theorem prime_73133 : Nat.Prime 73133 := prime_of_valid (c := cert_73133) (by decide)
theorem prime_73141 : Nat.Prime 73141 := prime_of_valid (c := cert_73141) (by decide)
theorem prime_73243 : Nat.Prime 73243 := prime_of_valid (c := cert_73243) (by decide)
theorem prime_73259 : Nat.Prime 73259 := prime_of_valid (c := cert_73259) (by decide)
theorem prime_73291 : Nat.Prime 73291 := prime_of_valid (c := cert_73291) (by decide)
theorem prime_73303 : Nat.Prime 73303 := prime_of_valid (c := cert_73303) (by decide)
theorem prime_73309 : Nat.Prime 73309 := prime_of_valid (c := cert_73309) (by decide)
theorem prime_73327 : Nat.Prime 73327 := prime_of_valid (c := cert_73327) (by decide)
theorem prime_73331 : Nat.Prime 73331 := prime_of_valid (c := cert_73331) (by decide)
theorem prime_73351 : Nat.Prime 73351 := prime_of_valid (c := cert_73351) (by decide)
theorem prime_73361 : Nat.Prime 73361 := prime_of_valid (c := cert_73361) (by decide)
theorem prime_73363 : Nat.Prime 73363 := prime_of_valid (c := cert_73363) (by decide)
theorem prime_73369 : Nat.Prime 73369 := prime_of_valid (c := cert_73369) (by decide)
theorem prime_73387 : Nat.Prime 73387 := prime_of_valid (c := cert_73387) (by decide)
theorem prime_73421 : Nat.Prime 73421 := prime_of_valid (c := cert_73421) (by decide)
theorem prime_73433 : Nat.Prime 73433 := prime_of_valid (c := cert_73433) (by decide)
theorem prime_73453 : Nat.Prime 73453 := prime_of_valid (c := cert_73453) (by decide)
theorem prime_73459 : Nat.Prime 73459 := prime_of_valid (c := cert_73459) (by decide)
theorem prime_73471 : Nat.Prime 73471 := prime_of_valid (c := cert_73471) (by decide)
theorem prime_73477 : Nat.Prime 73477 := prime_of_valid (c := cert_73477) (by decide)
theorem prime_73483 : Nat.Prime 73483 := prime_of_valid (c := cert_73483) (by decide)
theorem prime_73523 : Nat.Prime 73523 := prime_of_valid (c := cert_73523) (by decide)
theorem prime_73529 : Nat.Prime 73529 := prime_of_valid (c := cert_73529) (by decide)
theorem prime_73553 : Nat.Prime 73553 := prime_of_valid (c := cert_73553) (by decide)
theorem prime_73561 : Nat.Prime 73561 := prime_of_valid (c := cert_73561) (by decide)
theorem prime_73571 : Nat.Prime 73571 := prime_of_valid (c := cert_73571) (by decide)
theorem prime_73583 : Nat.Prime 73583 := prime_of_valid (c := cert_73583) (by decide)
theorem prime_73589 : Nat.Prime 73589 := prime_of_valid (c := cert_73589) (by decide)
theorem prime_73597 : Nat.Prime 73597 := prime_of_valid (c := cert_73597) (by decide)
theorem prime_73609 : Nat.Prime 73609 := prime_of_valid (c := cert_73609) (by decide)
theorem prime_73613 : Nat.Prime 73613 := prime_of_valid (c := cert_73613) (by decide)
theorem prime_73643 : Nat.Prime 73643 := prime_of_valid (c := cert_73643) (by decide)
theorem prime_73651 : Nat.Prime 73651 := prime_of_valid (c := cert_73651) (by decide)
theorem prime_73673 : Nat.Prime 73673 := prime_of_valid (c := cert_73673) (by decide)
theorem prime_73679 : Nat.Prime 73679 := prime_of_valid (c := cert_73679) (by decide)
theorem prime_73681 : Nat.Prime 73681 := prime_of_valid (c := cert_73681) (by decide)
theorem prime_73693 : Nat.Prime 73693 := prime_of_valid (c := cert_73693) (by decide)
theorem prime_73709 : Nat.Prime 73709 := prime_of_valid (c := cert_73709) (by decide)
theorem prime_73721 : Nat.Prime 73721 := prime_of_valid (c := cert_73721) (by decide)
theorem prime_73727 : Nat.Prime 73727 := prime_of_valid (c := cert_73727) (by decide)
theorem prime_73751 : Nat.Prime 73751 := prime_of_valid (c := cert_73751) (by decide)
theorem prime_73771 : Nat.Prime 73771 := prime_of_valid (c := cert_73771) (by decide)
theorem prime_73783 : Nat.Prime 73783 := prime_of_valid (c := cert_73783) (by decide)
theorem prime_73819 : Nat.Prime 73819 := prime_of_valid (c := cert_73819) (by decide)
theorem prime_73847 : Nat.Prime 73847 := prime_of_valid (c := cert_73847) (by decide)
theorem prime_73849 : Nat.Prime 73849 := prime_of_valid (c := cert_73849) (by decide)
theorem prime_73859 : Nat.Prime 73859 := prime_of_valid (c := cert_73859) (by decide)
theorem prime_73867 : Nat.Prime 73867 := prime_of_valid (c := cert_73867) (by decide)
theorem prime_73877 : Nat.Prime 73877 := prime_of_valid (c := cert_73877) (by decide)
theorem prime_73897 : Nat.Prime 73897 := prime_of_valid (c := cert_73897) (by decide)
theorem prime_73939 : Nat.Prime 73939 := prime_of_valid (c := cert_73939) (by decide)
theorem prime_73943 : Nat.Prime 73943 := prime_of_valid (c := cert_73943) (by decide)
theorem prime_73951 : Nat.Prime 73951 := prime_of_valid (c := cert_73951) (by decide)
theorem prime_73961 : Nat.Prime 73961 := prime_of_valid (c := cert_73961) (by decide)
theorem prime_73973 : Nat.Prime 73973 := prime_of_valid (c := cert_73973) (by decide)
theorem prime_73999 : Nat.Prime 73999 := prime_of_valid (c := cert_73999) (by decide)
theorem prime_74017 : Nat.Prime 74017 := prime_of_valid (c := cert_74017) (by decide)
theorem prime_74021 : Nat.Prime 74021 := prime_of_valid (c := cert_74021) (by decide)
theorem prime_74027 : Nat.Prime 74027 := prime_of_valid (c := cert_74027) (by decide)
theorem prime_74047 : Nat.Prime 74047 := prime_of_valid (c := cert_74047) (by decide)
theorem prime_74051 : Nat.Prime 74051 := prime_of_valid (c := cert_74051) (by decide)
theorem prime_74077 : Nat.Prime 74077 := prime_of_valid (c := cert_74077) (by decide)
theorem prime_74093 : Nat.Prime 74093 := prime_of_valid (c := cert_74093) (by decide)
theorem prime_74099 : Nat.Prime 74099 := prime_of_valid (c := cert_74099) (by decide)
theorem prime_74101 : Nat.Prime 74101 := prime_of_valid (c := cert_74101) (by decide)
theorem prime_74131 : Nat.Prime 74131 := prime_of_valid (c := cert_74131) (by decide)
theorem prime_74143 : Nat.Prime 74143 := prime_of_valid (c := cert_74143) (by decide)
theorem prime_74149 : Nat.Prime 74149 := prime_of_valid (c := cert_74149) (by decide)
theorem prime_74159 : Nat.Prime 74159 := prime_of_valid (c := cert_74159) (by decide)
theorem prime_74161 : Nat.Prime 74161 := prime_of_valid (c := cert_74161) (by decide)
theorem prime_74167 : Nat.Prime 74167 := prime_of_valid (c := cert_74167) (by decide)
theorem prime_74177 : Nat.Prime 74177 := prime_of_valid (c := cert_74177) (by decide)
theorem prime_74189 : Nat.Prime 74189 := prime_of_valid (c := cert_74189) (by decide)
theorem prime_74197 : Nat.Prime 74197 := prime_of_valid (c := cert_74197) (by decide)
theorem prime_74201 : Nat.Prime 74201 := prime_of_valid (c := cert_74201) (by decide)
theorem prime_74203 : Nat.Prime 74203 := prime_of_valid (c := cert_74203) (by decide)
theorem prime_74209 : Nat.Prime 74209 := prime_of_valid (c := cert_74209) (by decide)
theorem prime_74219 : Nat.Prime 74219 := prime_of_valid (c := cert_74219) (by decide)
theorem prime_74231 : Nat.Prime 74231 := prime_of_valid (c := cert_74231) (by decide)
theorem prime_74257 : Nat.Prime 74257 := prime_of_valid (c := cert_74257) (by decide)
theorem prime_74279 : Nat.Prime 74279 := prime_of_valid (c := cert_74279) (by decide)
theorem prime_74287 : Nat.Prime 74287 := prime_of_valid (c := cert_74287) (by decide)
theorem prime_74293 : Nat.Prime 74293 := prime_of_valid (c := cert_74293) (by decide)
theorem prime_74297 : Nat.Prime 74297 := prime_of_valid (c := cert_74297) (by decide)
theorem prime_74311 : Nat.Prime 74311 := prime_of_valid (c := cert_74311) (by decide)
theorem prime_74317 : Nat.Prime 74317 := prime_of_valid (c := cert_74317) (by decide)
theorem prime_74353 : Nat.Prime 74353 := prime_of_valid (c := cert_74353) (by decide)
theorem prime_74357 : Nat.Prime 74357 := prime_of_valid (c := cert_74357) (by decide)
theorem prime_74363 : Nat.Prime 74363 := prime_of_valid (c := cert_74363) (by decide)
theorem prime_74377 : Nat.Prime 74377 := prime_of_valid (c := cert_74377) (by decide)
theorem prime_74381 : Nat.Prime 74381 := prime_of_valid (c := cert_74381) (by decide)
theorem prime_74383 : Nat.Prime 74383 := prime_of_valid (c := cert_74383) (by decide)
theorem prime_74411 : Nat.Prime 74411 := prime_of_valid (c := cert_74411) (by decide)
theorem prime_74413 : Nat.Prime 74413 := prime_of_valid (c := cert_74413) (by decide)
theorem prime_74419 : Nat.Prime 74419 := prime_of_valid (c := cert_74419) (by decide)
theorem prime_74441 : Nat.Prime 74441 := prime_of_valid (c := cert_74441) (by decide)
theorem prime_74449 : Nat.Prime 74449 := prime_of_valid (c := cert_74449) (by decide)
theorem prime_74453 : Nat.Prime 74453 := prime_of_valid (c := cert_74453) (by decide)
theorem prime_74471 : Nat.Prime 74471 := prime_of_valid (c := cert_74471) (by decide)
theorem prime_74507 : Nat.Prime 74507 := prime_of_valid (c := cert_74507) (by decide)
theorem prime_74521 : Nat.Prime 74521 := prime_of_valid (c := cert_74521) (by decide)
theorem prime_74527 : Nat.Prime 74527 := prime_of_valid (c := cert_74527) (by decide)
theorem prime_74531 : Nat.Prime 74531 := prime_of_valid (c := cert_74531) (by decide)
theorem prime_74551 : Nat.Prime 74551 := prime_of_valid (c := cert_74551) (by decide)
theorem prime_74561 : Nat.Prime 74561 := prime_of_valid (c := cert_74561) (by decide)
theorem prime_74567 : Nat.Prime 74567 := prime_of_valid (c := cert_74567) (by decide)
theorem prime_74573 : Nat.Prime 74573 := prime_of_valid (c := cert_74573) (by decide)
theorem prime_74587 : Nat.Prime 74587 := prime_of_valid (c := cert_74587) (by decide)
theorem prime_74597 : Nat.Prime 74597 := prime_of_valid (c := cert_74597) (by decide)
theorem prime_74609 : Nat.Prime 74609 := prime_of_valid (c := cert_74609) (by decide)
theorem prime_74611 : Nat.Prime 74611 := prime_of_valid (c := cert_74611) (by decide)
theorem prime_74623 : Nat.Prime 74623 := prime_of_valid (c := cert_74623) (by decide)
theorem prime_74653 : Nat.Prime 74653 := prime_of_valid (c := cert_74653) (by decide)
theorem prime_74687 : Nat.Prime 74687 := prime_of_valid (c := cert_74687) (by decide)
theorem prime_74699 : Nat.Prime 74699 := prime_of_valid (c := cert_74699) (by decide)
theorem prime_74707 : Nat.Prime 74707 := prime_of_valid (c := cert_74707) (by decide)
theorem prime_74713 : Nat.Prime 74713 := prime_of_valid (c := cert_74713) (by decide)
theorem prime_74729 : Nat.Prime 74729 := prime_of_valid (c := cert_74729) (by decide)
theorem prime_74731 : Nat.Prime 74731 := prime_of_valid (c := cert_74731) (by decide)
theorem prime_74747 : Nat.Prime 74747 := prime_of_valid (c := cert_74747) (by decide)
theorem prime_74759 : Nat.Prime 74759 := prime_of_valid (c := cert_74759) (by decide)
theorem prime_74761 : Nat.Prime 74761 := prime_of_valid (c := cert_74761) (by decide)
theorem prime_74771 : Nat.Prime 74771 := prime_of_valid (c := cert_74771) (by decide)
theorem prime_74779 : Nat.Prime 74779 := prime_of_valid (c := cert_74779) (by decide)
theorem prime_74821 : Nat.Prime 74821 := prime_of_valid (c := cert_74821) (by decide)
theorem prime_74831 : Nat.Prime 74831 := prime_of_valid (c := cert_74831) (by decide)
theorem prime_74869 : Nat.Prime 74869 := prime_of_valid (c := cert_74869) (by decide)
theorem prime_74873 : Nat.Prime 74873 := prime_of_valid (c := cert_74873) (by decide)
theorem prime_74887 : Nat.Prime 74887 := prime_of_valid (c := cert_74887) (by decide)
theorem prime_74891 : Nat.Prime 74891 := prime_of_valid (c := cert_74891) (by decide)
theorem prime_74897 : Nat.Prime 74897 := prime_of_valid (c := cert_74897) (by decide)
theorem prime_74903 : Nat.Prime 74903 := prime_of_valid (c := cert_74903) (by decide)
theorem prime_74923 : Nat.Prime 74923 := prime_of_valid (c := cert_74923) (by decide)
theorem prime_74933 : Nat.Prime 74933 := prime_of_valid (c := cert_74933) (by decide)
theorem prime_74941 : Nat.Prime 74941 := prime_of_valid (c := cert_74941) (by decide)
theorem prime_74959 : Nat.Prime 74959 := prime_of_valid (c := cert_74959) (by decide)
theorem prime_75011 : Nat.Prime 75011 := prime_of_valid (c := cert_75011) (by decide)
theorem prime_75013 : Nat.Prime 75013 := prime_of_valid (c := cert_75013) (by decide)
theorem prime_75017 : Nat.Prime 75017 := prime_of_valid (c := cert_75017) (by decide)
theorem prime_75029 : Nat.Prime 75029 := prime_of_valid (c := cert_75029) (by decide)
theorem prime_75037 : Nat.Prime 75037 := prime_of_valid (c := cert_75037) (by decide)
theorem prime_75041 : Nat.Prime 75041 := prime_of_valid (c := cert_75041) (by decide)
theorem prime_75079 : Nat.Prime 75079 := prime_of_valid (c := cert_75079) (by decide)
theorem prime_75083 : Nat.Prime 75083 := prime_of_valid (c := cert_75083) (by decide)
theorem prime_75109 : Nat.Prime 75109 := prime_of_valid (c := cert_75109) (by decide)
theorem prime_75133 : Nat.Prime 75133 := prime_of_valid (c := cert_75133) (by decide)
theorem prime_75149 : Nat.Prime 75149 := prime_of_valid (c := cert_75149) (by decide)
theorem prime_75161 : Nat.Prime 75161 := prime_of_valid (c := cert_75161) (by decide)
theorem prime_75167 : Nat.Prime 75167 := prime_of_valid (c := cert_75167) (by decide)
theorem prime_75169 : Nat.Prime 75169 := prime_of_valid (c := cert_75169) (by decide)
theorem prime_75181 : Nat.Prime 75181 := prime_of_valid (c := cert_75181) (by decide)
theorem prime_75193 : Nat.Prime 75193 := prime_of_valid (c := cert_75193) (by decide)
theorem prime_75209 : Nat.Prime 75209 := prime_of_valid (c := cert_75209) (by decide)
theorem prime_75211 : Nat.Prime 75211 := prime_of_valid (c := cert_75211) (by decide)
theorem prime_75217 : Nat.Prime 75217 := prime_of_valid (c := cert_75217) (by decide)
theorem prime_75223 : Nat.Prime 75223 := prime_of_valid (c := cert_75223) (by decide)
theorem prime_75227 : Nat.Prime 75227 := prime_of_valid (c := cert_75227) (by decide)
theorem prime_75253 : Nat.Prime 75253 := prime_of_valid (c := cert_75253) (by decide)

#print axioms Elkies28.PrattData.prime_75253

end Elkies28.PrattData
