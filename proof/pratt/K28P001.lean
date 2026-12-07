import PrattCompact
import pratt.K28P000

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.PrattData
open Elkies28.PrattCompact

def cert_7927 : Cert := ⟨7927, 3, [(2, 1, cert_2), (3, 1, cert_3), (1321, 1, cert_1321)]⟩
def cert_7933 : Cert := ⟨7933, 2, [(2, 2, cert_2), (3, 1, cert_3), (661, 1, cert_661)]⟩
def cert_7937 : Cert := ⟨7937, 3, [(2, 8, cert_2), (31, 1, cert_31)]⟩
def cert_7949 : Cert := ⟨7949, 2, [(2, 2, cert_2), (1987, 1, cert_1987)]⟩
def cert_7951 : Cert := ⟨7951, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (53, 1, cert_53)]⟩
def cert_7963 : Cert := ⟨7963, 5, [(2, 1, cert_2), (3, 1, cert_3), (1327, 1, cert_1327)]⟩
def cert_7993 : Cert := ⟨7993, 5, [(2, 3, cert_2), (3, 3, cert_3), (37, 1, cert_37)]⟩
def cert_8009 : Cert := ⟨8009, 3, [(2, 3, cert_2), (7, 1, cert_7), (11, 1, cert_11), (13, 1, cert_13)]⟩
def cert_8011 : Cert := ⟨8011, 14, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (89, 1, cert_89)]⟩
def cert_8017 : Cert := ⟨8017, 5, [(2, 4, cert_2), (3, 1, cert_3), (167, 1, cert_167)]⟩
def cert_8039 : Cert := ⟨8039, 11, [(2, 1, cert_2), (4019, 1, cert_4019)]⟩
def cert_8053 : Cert := ⟨8053, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (61, 1, cert_61)]⟩
def cert_8059 : Cert := ⟨8059, 3, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (79, 1, cert_79)]⟩
def cert_8069 : Cert := ⟨8069, 2, [(2, 2, cert_2), (2017, 1, cert_2017)]⟩
def cert_8081 : Cert := ⟨8081, 3, [(2, 4, cert_2), (5, 1, cert_5), (101, 1, cert_101)]⟩
def cert_8087 : Cert := ⟨8087, 5, [(2, 1, cert_2), (13, 1, cert_13), (311, 1, cert_311)]⟩
def cert_8089 : Cert := ⟨8089, 17, [(2, 3, cert_2), (3, 1, cert_3), (337, 1, cert_337)]⟩
def cert_8093 : Cert := ⟨8093, 2, [(2, 2, cert_2), (7, 1, cert_7), (17, 2, cert_17)]⟩
def cert_8101 : Cert := ⟨8101, 6, [(2, 2, cert_2), (3, 4, cert_3), (5, 2, cert_5)]⟩
def cert_8111 : Cert := ⟨8111, 11, [(2, 1, cert_2), (5, 1, cert_5), (811, 1, cert_811)]⟩
def cert_8117 : Cert := ⟨8117, 2, [(2, 2, cert_2), (2029, 1, cert_2029)]⟩
def cert_8123 : Cert := ⟨8123, 2, [(2, 1, cert_2), (31, 1, cert_31), (131, 1, cert_131)]⟩
def cert_8147 : Cert := ⟨8147, 2, [(2, 1, cert_2), (4073, 1, cert_4073)]⟩
def cert_8161 : Cert := ⟨8161, 7, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17)]⟩
def cert_8167 : Cert := ⟨8167, 3, [(2, 1, cert_2), (3, 1, cert_3), (1361, 1, cert_1361)]⟩
def cert_8171 : Cert := ⟨8171, 2, [(2, 1, cert_2), (5, 1, cert_5), (19, 1, cert_19), (43, 1, cert_43)]⟩
def cert_8179 : Cert := ⟨8179, 2, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (47, 1, cert_47)]⟩
def cert_8191 : Cert := ⟨8191, 17, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_8209 : Cert := ⟨8209, 7, [(2, 4, cert_2), (3, 3, cert_3), (19, 1, cert_19)]⟩
def cert_8219 : Cert := ⟨8219, 2, [(2, 1, cert_2), (7, 1, cert_7), (587, 1, cert_587)]⟩
def cert_8221 : Cert := ⟨8221, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (137, 1, cert_137)]⟩
def cert_8231 : Cert := ⟨8231, 11, [(2, 1, cert_2), (5, 1, cert_5), (823, 1, cert_823)]⟩
def cert_8233 : Cert := ⟨8233, 10, [(2, 3, cert_2), (3, 1, cert_3), (7, 3, cert_7)]⟩
def cert_8237 : Cert := ⟨8237, 2, [(2, 2, cert_2), (29, 1, cert_29), (71, 1, cert_71)]⟩
def cert_8243 : Cert := ⟨8243, 2, [(2, 1, cert_2), (13, 1, cert_13), (317, 1, cert_317)]⟩
def cert_8263 : Cert := ⟨8263, 3, [(2, 1, cert_2), (3, 5, cert_3), (17, 1, cert_17)]⟩
def cert_8269 : Cert := ⟨8269, 2, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (53, 1, cert_53)]⟩
def cert_8273 : Cert := ⟨8273, 3, [(2, 4, cert_2), (11, 1, cert_11), (47, 1, cert_47)]⟩
def cert_8287 : Cert := ⟨8287, 3, [(2, 1, cert_2), (3, 1, cert_3), (1381, 1, cert_1381)]⟩
def cert_8291 : Cert := ⟨8291, 2, [(2, 1, cert_2), (5, 1, cert_5), (829, 1, cert_829)]⟩
def cert_8293 : Cert := ⟨8293, 2, [(2, 2, cert_2), (3, 1, cert_3), (691, 1, cert_691)]⟩
def cert_8297 : Cert := ⟨8297, 3, [(2, 3, cert_2), (17, 1, cert_17), (61, 1, cert_61)]⟩
def cert_8311 : Cert := ⟨8311, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (277, 1, cert_277)]⟩
def cert_8317 : Cert := ⟨8317, 6, [(2, 2, cert_2), (3, 3, cert_3), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_8329 : Cert := ⟨8329, 7, [(2, 3, cert_2), (3, 1, cert_3), (347, 1, cert_347)]⟩
def cert_8353 : Cert := ⟨8353, 5, [(2, 5, cert_2), (3, 2, cert_3), (29, 1, cert_29)]⟩
def cert_8363 : Cert := ⟨8363, 2, [(2, 1, cert_2), (37, 1, cert_37), (113, 1, cert_113)]⟩
def cert_8369 : Cert := ⟨8369, 3, [(2, 4, cert_2), (523, 1, cert_523)]⟩
def cert_8377 : Cert := ⟨8377, 5, [(2, 3, cert_2), (3, 1, cert_3), (349, 1, cert_349)]⟩
def cert_8387 : Cert := ⟨8387, 2, [(2, 1, cert_2), (7, 1, cert_7), (599, 1, cert_599)]⟩
def cert_8389 : Cert := ⟨8389, 6, [(2, 2, cert_2), (3, 2, cert_3), (233, 1, cert_233)]⟩
def cert_8419 : Cert := ⟨8419, 3, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (61, 1, cert_61)]⟩
def cert_8423 : Cert := ⟨8423, 5, [(2, 1, cert_2), (4211, 1, cert_4211)]⟩
def cert_8429 : Cert := ⟨8429, 2, [(2, 2, cert_2), (7, 2, cert_7), (43, 1, cert_43)]⟩
def cert_8431 : Cert := ⟨8431, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (281, 1, cert_281)]⟩
def cert_8443 : Cert := ⟨8443, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (67, 1, cert_67)]⟩
def cert_8447 : Cert := ⟨8447, 5, [(2, 1, cert_2), (41, 1, cert_41), (103, 1, cert_103)]⟩
def cert_8461 : Cert := ⟨8461, 6, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (47, 1, cert_47)]⟩
def cert_8467 : Cert := ⟨8467, 2, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (83, 1, cert_83)]⟩
def cert_8501 : Cert := ⟨8501, 7, [(2, 2, cert_2), (5, 3, cert_5), (17, 1, cert_17)]⟩
def cert_8513 : Cert := ⟨8513, 5, [(2, 6, cert_2), (7, 1, cert_7), (19, 1, cert_19)]⟩
def cert_8521 : Cert := ⟨8521, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (71, 1, cert_71)]⟩
def cert_8527 : Cert := ⟨8527, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (29, 1, cert_29)]⟩
def cert_8537 : Cert := ⟨8537, 3, [(2, 3, cert_2), (11, 1, cert_11), (97, 1, cert_97)]⟩
def cert_8539 : Cert := ⟨8539, 2, [(2, 1, cert_2), (3, 1, cert_3), (1423, 1, cert_1423)]⟩
def cert_8543 : Cert := ⟨8543, 5, [(2, 1, cert_2), (4271, 1, cert_4271)]⟩
def cert_8563 : Cert := ⟨8563, 2, [(2, 1, cert_2), (3, 1, cert_3), (1427, 1, cert_1427)]⟩
def cert_8573 : Cert := ⟨8573, 2, [(2, 2, cert_2), (2143, 1, cert_2143)]⟩
def cert_8581 : Cert := ⟨8581, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (13, 1, cert_13)]⟩
def cert_8597 : Cert := ⟨8597, 2, [(2, 2, cert_2), (7, 1, cert_7), (307, 1, cert_307)]⟩
def cert_8599 : Cert := ⟨8599, 3, [(2, 1, cert_2), (3, 1, cert_3), (1433, 1, cert_1433)]⟩
def cert_8609 : Cert := ⟨8609, 3, [(2, 5, cert_2), (269, 1, cert_269)]⟩
def cert_8623 : Cert := ⟨8623, 3, [(2, 1, cert_2), (3, 2, cert_3), (479, 1, cert_479)]⟩
def cert_8627 : Cert := ⟨8627, 2, [(2, 1, cert_2), (19, 1, cert_19), (227, 1, cert_227)]⟩
def cert_8629 : Cert := ⟨8629, 6, [(2, 2, cert_2), (3, 1, cert_3), (719, 1, cert_719)]⟩
def cert_8641 : Cert := ⟨8641, 17, [(2, 6, cert_2), (3, 3, cert_3), (5, 1, cert_5)]⟩
def cert_8647 : Cert := ⟨8647, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (131, 1, cert_131)]⟩
def cert_8663 : Cert := ⟨8663, 5, [(2, 1, cert_2), (61, 1, cert_61), (71, 1, cert_71)]⟩
def cert_8669 : Cert := ⟨8669, 2, [(2, 2, cert_2), (11, 1, cert_11), (197, 1, cert_197)]⟩
def cert_8677 : Cert := ⟨8677, 2, [(2, 2, cert_2), (3, 2, cert_3), (241, 1, cert_241)]⟩
def cert_8681 : Cert := ⟨8681, 15, [(2, 3, cert_2), (5, 1, cert_5), (7, 1, cert_7), (31, 1, cert_31)]⟩
def cert_8689 : Cert := ⟨8689, 13, [(2, 4, cert_2), (3, 1, cert_3), (181, 1, cert_181)]⟩
def cert_8693 : Cert := ⟨8693, 2, [(2, 2, cert_2), (41, 1, cert_41), (53, 1, cert_53)]⟩
def cert_8699 : Cert := ⟨8699, 2, [(2, 1, cert_2), (4349, 1, cert_4349)]⟩
def cert_8707 : Cert := ⟨8707, 5, [(2, 1, cert_2), (3, 1, cert_3), (1451, 1, cert_1451)]⟩
def cert_8713 : Cert := ⟨8713, 5, [(2, 3, cert_2), (3, 2, cert_3), (11, 2, cert_11)]⟩
def cert_8719 : Cert := ⟨8719, 3, [(2, 1, cert_2), (3, 1, cert_3), (1453, 1, cert_1453)]⟩
def cert_8731 : Cert := ⟨8731, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (97, 1, cert_97)]⟩
def cert_8737 : Cert := ⟨8737, 5, [(2, 5, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_8741 : Cert := ⟨8741, 2, [(2, 2, cert_2), (5, 1, cert_5), (19, 1, cert_19), (23, 1, cert_23)]⟩
def cert_8747 : Cert := ⟨8747, 2, [(2, 1, cert_2), (4373, 1, cert_4373)]⟩
def cert_8753 : Cert := ⟨8753, 3, [(2, 4, cert_2), (547, 1, cert_547)]⟩
def cert_8761 : Cert := ⟨8761, 23, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (73, 1, cert_73)]⟩
def cert_8779 : Cert := ⟨8779, 11, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (19, 1, cert_19)]⟩
def cert_8783 : Cert := ⟨8783, 5, [(2, 1, cert_2), (4391, 1, cert_4391)]⟩
def cert_8803 : Cert := ⟨8803, 2, [(2, 1, cert_2), (3, 3, cert_3), (163, 1, cert_163)]⟩
def cert_8807 : Cert := ⟨8807, 5, [(2, 1, cert_2), (7, 1, cert_7), (17, 1, cert_17), (37, 1, cert_37)]⟩
def cert_8819 : Cert := ⟨8819, 2, [(2, 1, cert_2), (4409, 1, cert_4409)]⟩
def cert_8821 : Cert := ⟨8821, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 2, cert_7)]⟩
def cert_8831 : Cert := ⟨8831, 7, [(2, 1, cert_2), (5, 1, cert_5), (883, 1, cert_883)]⟩
def cert_8837 : Cert := ⟨8837, 2, [(2, 2, cert_2), (47, 2, cert_47)]⟩
def cert_8839 : Cert := ⟨8839, 3, [(2, 1, cert_2), (3, 2, cert_3), (491, 1, cert_491)]⟩
def cert_8849 : Cert := ⟨8849, 3, [(2, 4, cert_2), (7, 1, cert_7), (79, 1, cert_79)]⟩
def cert_8861 : Cert := ⟨8861, 2, [(2, 2, cert_2), (5, 1, cert_5), (443, 1, cert_443)]⟩
def cert_8863 : Cert := ⟨8863, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (211, 1, cert_211)]⟩
def cert_8867 : Cert := ⟨8867, 2, [(2, 1, cert_2), (11, 1, cert_11), (13, 1, cert_13), (31, 1, cert_31)]⟩
def cert_8887 : Cert := ⟨8887, 3, [(2, 1, cert_2), (3, 1, cert_3), (1481, 1, cert_1481)]⟩
def cert_8893 : Cert := ⟨8893, 5, [(2, 2, cert_2), (3, 2, cert_3), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_8923 : Cert := ⟨8923, 2, [(2, 1, cert_2), (3, 1, cert_3), (1487, 1, cert_1487)]⟩
def cert_8929 : Cert := ⟨8929, 11, [(2, 5, cert_2), (3, 2, cert_3), (31, 1, cert_31)]⟩
def cert_8933 : Cert := ⟨8933, 2, [(2, 2, cert_2), (7, 1, cert_7), (11, 1, cert_11), (29, 1, cert_29)]⟩
def cert_8941 : Cert := ⟨8941, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (149, 1, cert_149)]⟩
def cert_8951 : Cert := ⟨8951, 13, [(2, 1, cert_2), (5, 2, cert_5), (179, 1, cert_179)]⟩
def cert_8963 : Cert := ⟨8963, 2, [(2, 1, cert_2), (4481, 1, cert_4481)]⟩
def cert_8969 : Cert := ⟨8969, 3, [(2, 3, cert_2), (19, 1, cert_19), (59, 1, cert_59)]⟩
def cert_8971 : Cert := ⟨8971, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (23, 1, cert_23)]⟩
def cert_8999 : Cert := ⟨8999, 7, [(2, 1, cert_2), (11, 1, cert_11), (409, 1, cert_409)]⟩
def cert_9001 : Cert := ⟨9001, 7, [(2, 3, cert_2), (3, 2, cert_3), (5, 3, cert_5)]⟩
def cert_9007 : Cert := ⟨9007, 3, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (79, 1, cert_79)]⟩
def cert_9011 : Cert := ⟨9011, 2, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (53, 1, cert_53)]⟩
def cert_9013 : Cert := ⟨9013, 5, [(2, 2, cert_2), (3, 1, cert_3), (751, 1, cert_751)]⟩
def cert_9029 : Cert := ⟨9029, 2, [(2, 2, cert_2), (37, 1, cert_37), (61, 1, cert_61)]⟩
def cert_9041 : Cert := ⟨9041, 3, [(2, 4, cert_2), (5, 1, cert_5), (113, 1, cert_113)]⟩
def cert_9043 : Cert := ⟨9043, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (137, 1, cert_137)]⟩
def cert_9049 : Cert := ⟨9049, 7, [(2, 3, cert_2), (3, 1, cert_3), (13, 1, cert_13), (29, 1, cert_29)]⟩
def cert_9059 : Cert := ⟨9059, 2, [(2, 1, cert_2), (7, 1, cert_7), (647, 1, cert_647)]⟩
def cert_9067 : Cert := ⟨9067, 3, [(2, 1, cert_2), (3, 1, cert_3), (1511, 1, cert_1511)]⟩
def cert_9091 : Cert := ⟨9091, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (101, 1, cert_101)]⟩
def cert_9103 : Cert := ⟨9103, 6, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (41, 1, cert_41)]⟩
def cert_9109 : Cert := ⟨9109, 10, [(2, 2, cert_2), (3, 2, cert_3), (11, 1, cert_11), (23, 1, cert_23)]⟩
def cert_9127 : Cert := ⟨9127, 3, [(2, 1, cert_2), (3, 3, cert_3), (13, 2, cert_13)]⟩
def cert_9133 : Cert := ⟨9133, 6, [(2, 2, cert_2), (3, 1, cert_3), (761, 1, cert_761)]⟩
def cert_9137 : Cert := ⟨9137, 3, [(2, 4, cert_2), (571, 1, cert_571)]⟩
def cert_9151 : Cert := ⟨9151, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (61, 1, cert_61)]⟩
def cert_9157 : Cert := ⟨9157, 6, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (109, 1, cert_109)]⟩
def cert_9161 : Cert := ⟨9161, 3, [(2, 3, cert_2), (5, 1, cert_5), (229, 1, cert_229)]⟩
def cert_9173 : Cert := ⟨9173, 2, [(2, 2, cert_2), (2293, 1, cert_2293)]⟩
def cert_9181 : Cert := ⟨9181, 2, [(2, 2, cert_2), (3, 3, cert_3), (5, 1, cert_5), (17, 1, cert_17)]⟩
def cert_9187 : Cert := ⟨9187, 3, [(2, 1, cert_2), (3, 1, cert_3), (1531, 1, cert_1531)]⟩
def cert_9199 : Cert := ⟨9199, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (73, 1, cert_73)]⟩
def cert_9203 : Cert := ⟨9203, 2, [(2, 1, cert_2), (43, 1, cert_43), (107, 1, cert_107)]⟩
def cert_9209 : Cert := ⟨9209, 3, [(2, 3, cert_2), (1151, 1, cert_1151)]⟩
def cert_9221 : Cert := ⟨9221, 2, [(2, 2, cert_2), (5, 1, cert_5), (461, 1, cert_461)]⟩
def cert_9227 : Cert := ⟨9227, 2, [(2, 1, cert_2), (7, 1, cert_7), (659, 1, cert_659)]⟩
def cert_9239 : Cert := ⟨9239, 19, [(2, 1, cert_2), (31, 1, cert_31), (149, 1, cert_149)]⟩
def cert_9241 : Cert := ⟨9241, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_9257 : Cert := ⟨9257, 3, [(2, 3, cert_2), (13, 1, cert_13), (89, 1, cert_89)]⟩
def cert_9277 : Cert := ⟨9277, 5, [(2, 2, cert_2), (3, 1, cert_3), (773, 1, cert_773)]⟩
def cert_9281 : Cert := ⟨9281, 3, [(2, 6, cert_2), (5, 1, cert_5), (29, 1, cert_29)]⟩
def cert_9283 : Cert := ⟨9283, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_9293 : Cert := ⟨9293, 2, [(2, 2, cert_2), (23, 1, cert_23), (101, 1, cert_101)]⟩
def cert_9311 : Cert := ⟨9311, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 2, cert_7), (19, 1, cert_19)]⟩
def cert_9319 : Cert := ⟨9319, 3, [(2, 1, cert_2), (3, 1, cert_3), (1553, 1, cert_1553)]⟩
def cert_9323 : Cert := ⟨9323, 2, [(2, 1, cert_2), (59, 1, cert_59), (79, 1, cert_79)]⟩
def cert_9337 : Cert := ⟨9337, 5, [(2, 3, cert_2), (3, 1, cert_3), (389, 1, cert_389)]⟩
def cert_9341 : Cert := ⟨9341, 2, [(2, 2, cert_2), (5, 1, cert_5), (467, 1, cert_467)]⟩
def cert_9343 : Cert := ⟨9343, 5, [(2, 1, cert_2), (3, 3, cert_3), (173, 1, cert_173)]⟩
def cert_9349 : Cert := ⟨9349, 2, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (41, 1, cert_41)]⟩
def cert_9371 : Cert := ⟨9371, 2, [(2, 1, cert_2), (5, 1, cert_5), (937, 1, cert_937)]⟩
def cert_9377 : Cert := ⟨9377, 3, [(2, 5, cert_2), (293, 1, cert_293)]⟩
def cert_9391 : Cert := ⟨9391, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (313, 1, cert_313)]⟩
def cert_9397 : Cert := ⟨9397, 2, [(2, 2, cert_2), (3, 4, cert_3), (29, 1, cert_29)]⟩
def cert_9403 : Cert := ⟨9403, 3, [(2, 1, cert_2), (3, 1, cert_3), (1567, 1, cert_1567)]⟩
def cert_9413 : Cert := ⟨9413, 3, [(2, 2, cert_2), (13, 1, cert_13), (181, 1, cert_181)]⟩
def cert_9419 : Cert := ⟨9419, 2, [(2, 1, cert_2), (17, 1, cert_17), (277, 1, cert_277)]⟩
def cert_9421 : Cert := ⟨9421, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (157, 1, cert_157)]⟩
def cert_9431 : Cert := ⟨9431, 7, [(2, 1, cert_2), (5, 1, cert_5), (23, 1, cert_23), (41, 1, cert_41)]⟩
def cert_9433 : Cert := ⟨9433, 5, [(2, 3, cert_2), (3, 2, cert_3), (131, 1, cert_131)]⟩
def cert_9437 : Cert := ⟨9437, 2, [(2, 2, cert_2), (7, 1, cert_7), (337, 1, cert_337)]⟩
def cert_9439 : Cert := ⟨9439, 22, [(2, 1, cert_2), (3, 1, cert_3), (11, 2, cert_11), (13, 1, cert_13)]⟩
def cert_9461 : Cert := ⟨9461, 3, [(2, 2, cert_2), (5, 1, cert_5), (11, 1, cert_11), (43, 1, cert_43)]⟩
def cert_9463 : Cert := ⟨9463, 3, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (83, 1, cert_83)]⟩
def cert_9467 : Cert := ⟨9467, 2, [(2, 1, cert_2), (4733, 1, cert_4733)]⟩
def cert_9473 : Cert := ⟨9473, 3, [(2, 8, cert_2), (37, 1, cert_37)]⟩
def cert_9479 : Cert := ⟨9479, 7, [(2, 1, cert_2), (7, 1, cert_7), (677, 1, cert_677)]⟩
def cert_9491 : Cert := ⟨9491, 2, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (73, 1, cert_73)]⟩
def cert_9497 : Cert := ⟨9497, 3, [(2, 3, cert_2), (1187, 1, cert_1187)]⟩
def cert_9511 : Cert := ⟨9511, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (317, 1, cert_317)]⟩
def cert_9521 : Cert := ⟨9521, 3, [(2, 4, cert_2), (5, 1, cert_5), (7, 1, cert_7), (17, 1, cert_17)]⟩
def cert_9533 : Cert := ⟨9533, 2, [(2, 2, cert_2), (2383, 1, cert_2383)]⟩
def cert_9539 : Cert := ⟨9539, 2, [(2, 1, cert_2), (19, 1, cert_19), (251, 1, cert_251)]⟩
def cert_9547 : Cert := ⟨9547, 2, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (43, 1, cert_43)]⟩
def cert_9551 : Cert := ⟨9551, 11, [(2, 1, cert_2), (5, 2, cert_5), (191, 1, cert_191)]⟩
def cert_9587 : Cert := ⟨9587, 2, [(2, 1, cert_2), (4793, 1, cert_4793)]⟩
def cert_9601 : Cert := ⟨9601, 13, [(2, 7, cert_2), (3, 1, cert_3), (5, 2, cert_5)]⟩
def cert_9613 : Cert := ⟨9613, 2, [(2, 2, cert_2), (3, 3, cert_3), (89, 1, cert_89)]⟩
def cert_9619 : Cert := ⟨9619, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (229, 1, cert_229)]⟩
def cert_9623 : Cert := ⟨9623, 5, [(2, 1, cert_2), (17, 1, cert_17), (283, 1, cert_283)]⟩
def cert_9629 : Cert := ⟨9629, 2, [(2, 2, cert_2), (29, 1, cert_29), (83, 1, cert_83)]⟩
def cert_9631 : Cert := ⟨9631, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (107, 1, cert_107)]⟩
def cert_9643 : Cert := ⟨9643, 2, [(2, 1, cert_2), (3, 1, cert_3), (1607, 1, cert_1607)]⟩
def cert_9649 : Cert := ⟨9649, 7, [(2, 4, cert_2), (3, 2, cert_3), (67, 1, cert_67)]⟩
def cert_9661 : Cert := ⟨9661, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (23, 1, cert_23)]⟩
def cert_9677 : Cert := ⟨9677, 2, [(2, 2, cert_2), (41, 1, cert_41), (59, 1, cert_59)]⟩
def cert_9679 : Cert := ⟨9679, 3, [(2, 1, cert_2), (3, 1, cert_3), (1613, 1, cert_1613)]⟩
def cert_9689 : Cert := ⟨9689, 3, [(2, 3, cert_2), (7, 1, cert_7), (173, 1, cert_173)]⟩
def cert_9697 : Cert := ⟨9697, 10, [(2, 5, cert_2), (3, 1, cert_3), (101, 1, cert_101)]⟩
def cert_9719 : Cert := ⟨9719, 17, [(2, 1, cert_2), (43, 1, cert_43), (113, 1, cert_113)]⟩
def cert_9721 : Cert := ⟨9721, 7, [(2, 3, cert_2), (3, 5, cert_3), (5, 1, cert_5)]⟩
def cert_9733 : Cert := ⟨9733, 2, [(2, 2, cert_2), (3, 1, cert_3), (811, 1, cert_811)]⟩
def cert_9739 : Cert := ⟨9739, 3, [(2, 1, cert_2), (3, 2, cert_3), (541, 1, cert_541)]⟩
def cert_9743 : Cert := ⟨9743, 5, [(2, 1, cert_2), (4871, 1, cert_4871)]⟩
def cert_9749 : Cert := ⟨9749, 2, [(2, 2, cert_2), (2437, 1, cert_2437)]⟩
def cert_9767 : Cert := ⟨9767, 5, [(2, 1, cert_2), (19, 1, cert_19), (257, 1, cert_257)]⟩
def cert_9769 : Cert := ⟨9769, 13, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (37, 1, cert_37)]⟩
def cert_9781 : Cert := ⟨9781, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (163, 1, cert_163)]⟩
def cert_9787 : Cert := ⟨9787, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (233, 1, cert_233)]⟩
def cert_9791 : Cert := ⟨9791, 11, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (89, 1, cert_89)]⟩
def cert_9803 : Cert := ⟨9803, 2, [(2, 1, cert_2), (13, 2, cert_13), (29, 1, cert_29)]⟩
def cert_9811 : Cert := ⟨9811, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (109, 1, cert_109)]⟩
def cert_9817 : Cert := ⟨9817, 5, [(2, 3, cert_2), (3, 1, cert_3), (409, 1, cert_409)]⟩
def cert_9829 : Cert := ⟨9829, 10, [(2, 2, cert_2), (3, 3, cert_3), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_9833 : Cert := ⟨9833, 3, [(2, 3, cert_2), (1229, 1, cert_1229)]⟩
def cert_9839 : Cert := ⟨9839, 7, [(2, 1, cert_2), (4919, 1, cert_4919)]⟩
def cert_9851 : Cert := ⟨9851, 2, [(2, 1, cert_2), (5, 2, cert_5), (197, 1, cert_197)]⟩
def cert_9857 : Cert := ⟨9857, 5, [(2, 7, cert_2), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_9859 : Cert := ⟨9859, 2, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (53, 1, cert_53)]⟩
def cert_9871 : Cert := ⟨9871, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (47, 1, cert_47)]⟩
def cert_9883 : Cert := ⟨9883, 2, [(2, 1, cert_2), (3, 4, cert_3), (61, 1, cert_61)]⟩
def cert_9887 : Cert := ⟨9887, 5, [(2, 1, cert_2), (4943, 1, cert_4943)]⟩
def cert_9901 : Cert := ⟨9901, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 2, cert_5), (11, 1, cert_11)]⟩
def cert_9907 : Cert := ⟨9907, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (127, 1, cert_127)]⟩
def cert_9923 : Cert := ⟨9923, 2, [(2, 1, cert_2), (11, 2, cert_11), (41, 1, cert_41)]⟩
def cert_9929 : Cert := ⟨9929, 3, [(2, 3, cert_2), (17, 1, cert_17), (73, 1, cert_73)]⟩
def cert_9931 : Cert := ⟨9931, 10, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (331, 1, cert_331)]⟩
def cert_9941 : Cert := ⟨9941, 2, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (71, 1, cert_71)]⟩
def cert_9949 : Cert := ⟨9949, 2, [(2, 2, cert_2), (3, 1, cert_3), (829, 1, cert_829)]⟩
def cert_9967 : Cert := ⟨9967, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (151, 1, cert_151)]⟩
def cert_9973 : Cert := ⟨9973, 11, [(2, 2, cert_2), (3, 2, cert_3), (277, 1, cert_277)]⟩
def cert_10007 : Cert := ⟨10007, 5, [(2, 1, cert_2), (5003, 1, cert_5003)]⟩
def cert_10009 : Cert := ⟨10009, 11, [(2, 3, cert_2), (3, 2, cert_3), (139, 1, cert_139)]⟩
def cert_10037 : Cert := ⟨10037, 2, [(2, 2, cert_2), (13, 1, cert_13), (193, 1, cert_193)]⟩
def cert_10039 : Cert := ⟨10039, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (239, 1, cert_239)]⟩
def cert_10061 : Cert := ⟨10061, 3, [(2, 2, cert_2), (5, 1, cert_5), (503, 1, cert_503)]⟩
def cert_10067 : Cert := ⟨10067, 2, [(2, 1, cert_2), (7, 1, cert_7), (719, 1, cert_719)]⟩
def cert_10069 : Cert := ⟨10069, 2, [(2, 2, cert_2), (3, 1, cert_3), (839, 1, cert_839)]⟩
def cert_10079 : Cert := ⟨10079, 11, [(2, 1, cert_2), (5039, 1, cert_5039)]⟩
def cert_10091 : Cert := ⟨10091, 2, [(2, 1, cert_2), (5, 1, cert_5), (1009, 1, cert_1009)]⟩
def cert_10093 : Cert := ⟨10093, 2, [(2, 2, cert_2), (3, 1, cert_3), (29, 2, cert_29)]⟩
def cert_10099 : Cert := ⟨10099, 2, [(2, 1, cert_2), (3, 3, cert_3), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_10103 : Cert := ⟨10103, 5, [(2, 1, cert_2), (5051, 1, cert_5051)]⟩
def cert_10111 : Cert := ⟨10111, 12, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (337, 1, cert_337)]⟩
def cert_10133 : Cert := ⟨10133, 2, [(2, 2, cert_2), (17, 1, cert_17), (149, 1, cert_149)]⟩
def cert_10139 : Cert := ⟨10139, 2, [(2, 1, cert_2), (37, 1, cert_37), (137, 1, cert_137)]⟩
def cert_10141 : Cert := ⟨10141, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 2, cert_13)]⟩
def cert_10151 : Cert := ⟨10151, 7, [(2, 1, cert_2), (5, 2, cert_5), (7, 1, cert_7), (29, 1, cert_29)]⟩
def cert_10159 : Cert := ⟨10159, 3, [(2, 1, cert_2), (3, 1, cert_3), (1693, 1, cert_1693)]⟩
def cert_10163 : Cert := ⟨10163, 2, [(2, 1, cert_2), (5081, 1, cert_5081)]⟩
def cert_10169 : Cert := ⟨10169, 3, [(2, 3, cert_2), (31, 1, cert_31), (41, 1, cert_41)]⟩
def cert_10177 : Cert := ⟨10177, 7, [(2, 6, cert_2), (3, 1, cert_3), (53, 1, cert_53)]⟩
def cert_10181 : Cert := ⟨10181, 2, [(2, 2, cert_2), (5, 1, cert_5), (509, 1, cert_509)]⟩
def cert_10193 : Cert := ⟨10193, 3, [(2, 4, cert_2), (7, 2, cert_7), (13, 1, cert_13)]⟩
def cert_10211 : Cert := ⟨10211, 6, [(2, 1, cert_2), (5, 1, cert_5), (1021, 1, cert_1021)]⟩
def cert_10223 : Cert := ⟨10223, 5, [(2, 1, cert_2), (19, 1, cert_19), (269, 1, cert_269)]⟩
def cert_10243 : Cert := ⟨10243, 7, [(2, 1, cert_2), (3, 2, cert_3), (569, 1, cert_569)]⟩
def cert_10247 : Cert := ⟨10247, 5, [(2, 1, cert_2), (47, 1, cert_47), (109, 1, cert_109)]⟩
def cert_10253 : Cert := ⟨10253, 2, [(2, 2, cert_2), (11, 1, cert_11), (233, 1, cert_233)]⟩
def cert_10259 : Cert := ⟨10259, 2, [(2, 1, cert_2), (23, 1, cert_23), (223, 1, cert_223)]⟩
def cert_10267 : Cert := ⟨10267, 2, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (59, 1, cert_59)]⟩
def cert_10271 : Cert := ⟨10271, 7, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (79, 1, cert_79)]⟩
def cert_10273 : Cert := ⟨10273, 10, [(2, 5, cert_2), (3, 1, cert_3), (107, 1, cert_107)]⟩
def cert_10289 : Cert := ⟨10289, 3, [(2, 4, cert_2), (643, 1, cert_643)]⟩
def cert_10301 : Cert := ⟨10301, 2, [(2, 2, cert_2), (5, 2, cert_5), (103, 1, cert_103)]⟩
def cert_10303 : Cert := ⟨10303, 3, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (101, 1, cert_101)]⟩
def cert_10313 : Cert := ⟨10313, 3, [(2, 3, cert_2), (1289, 1, cert_1289)]⟩
def cert_10321 : Cert := ⟨10321, 7, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (43, 1, cert_43)]⟩
def cert_10331 : Cert := ⟨10331, 2, [(2, 1, cert_2), (5, 1, cert_5), (1033, 1, cert_1033)]⟩
def cert_10333 : Cert := ⟨10333, 5, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (41, 1, cert_41)]⟩
def cert_10337 : Cert := ⟨10337, 3, [(2, 5, cert_2), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_10343 : Cert := ⟨10343, 5, [(2, 1, cert_2), (5171, 1, cert_5171)]⟩
def cert_10357 : Cert := ⟨10357, 2, [(2, 2, cert_2), (3, 1, cert_3), (863, 1, cert_863)]⟩
def cert_10369 : Cert := ⟨10369, 13, [(2, 7, cert_2), (3, 4, cert_3)]⟩
def cert_10391 : Cert := ⟨10391, 19, [(2, 1, cert_2), (5, 1, cert_5), (1039, 1, cert_1039)]⟩
def cert_10399 : Cert := ⟨10399, 6, [(2, 1, cert_2), (3, 1, cert_3), (1733, 1, cert_1733)]⟩
def cert_10427 : Cert := ⟨10427, 2, [(2, 1, cert_2), (13, 1, cert_13), (401, 1, cert_401)]⟩
def cert_10429 : Cert := ⟨10429, 7, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (79, 1, cert_79)]⟩
def cert_10433 : Cert := ⟨10433, 3, [(2, 6, cert_2), (163, 1, cert_163)]⟩
def cert_10453 : Cert := ⟨10453, 5, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (67, 1, cert_67)]⟩
def cert_10457 : Cert := ⟨10457, 3, [(2, 3, cert_2), (1307, 1, cert_1307)]⟩
def cert_10459 : Cert := ⟨10459, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (83, 1, cert_83)]⟩
def cert_10463 : Cert := ⟨10463, 5, [(2, 1, cert_2), (5231, 1, cert_5231)]⟩
def cert_10477 : Cert := ⟨10477, 2, [(2, 2, cert_2), (3, 3, cert_3), (97, 1, cert_97)]⟩
def cert_10487 : Cert := ⟨10487, 5, [(2, 1, cert_2), (7, 2, cert_7), (107, 1, cert_107)]⟩
def cert_10499 : Cert := ⟨10499, 2, [(2, 1, cert_2), (29, 1, cert_29), (181, 1, cert_181)]⟩
def cert_10501 : Cert := ⟨10501, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 3, cert_5), (7, 1, cert_7)]⟩
def cert_10513 : Cert := ⟨10513, 7, [(2, 4, cert_2), (3, 2, cert_3), (73, 1, cert_73)]⟩
def cert_10529 : Cert := ⟨10529, 3, [(2, 5, cert_2), (7, 1, cert_7), (47, 1, cert_47)]⟩
def cert_10531 : Cert := ⟨10531, 3, [(2, 1, cert_2), (3, 4, cert_3), (5, 1, cert_5), (13, 1, cert_13)]⟩
def cert_10559 : Cert := ⟨10559, 23, [(2, 1, cert_2), (5279, 1, cert_5279)]⟩
def cert_10567 : Cert := ⟨10567, 6, [(2, 1, cert_2), (3, 2, cert_3), (587, 1, cert_587)]⟩
def cert_10589 : Cert := ⟨10589, 2, [(2, 2, cert_2), (2647, 1, cert_2647)]⟩
def cert_10597 : Cert := ⟨10597, 5, [(2, 2, cert_2), (3, 1, cert_3), (883, 1, cert_883)]⟩
def cert_10601 : Cert := ⟨10601, 3, [(2, 3, cert_2), (5, 2, cert_5), (53, 1, cert_53)]⟩
def cert_10607 : Cert := ⟨10607, 5, [(2, 1, cert_2), (5303, 1, cert_5303)]⟩
def cert_10613 : Cert := ⟨10613, 2, [(2, 2, cert_2), (7, 1, cert_7), (379, 1, cert_379)]⟩
def cert_10627 : Cert := ⟨10627, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (23, 1, cert_23)]⟩
def cert_10631 : Cert := ⟨10631, 11, [(2, 1, cert_2), (5, 1, cert_5), (1063, 1, cert_1063)]⟩
def cert_10639 : Cert := ⟨10639, 6, [(2, 1, cert_2), (3, 3, cert_3), (197, 1, cert_197)]⟩
def cert_10651 : Cert := ⟨10651, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (71, 1, cert_71)]⟩
def cert_10657 : Cert := ⟨10657, 7, [(2, 5, cert_2), (3, 2, cert_3), (37, 1, cert_37)]⟩
def cert_10663 : Cert := ⟨10663, 3, [(2, 1, cert_2), (3, 1, cert_3), (1777, 1, cert_1777)]⟩
def cert_10667 : Cert := ⟨10667, 2, [(2, 1, cert_2), (5333, 1, cert_5333)]⟩
def cert_10687 : Cert := ⟨10687, 5, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (137, 1, cert_137)]⟩
def cert_10691 : Cert := ⟨10691, 2, [(2, 1, cert_2), (5, 1, cert_5), (1069, 1, cert_1069)]⟩
def cert_10709 : Cert := ⟨10709, 2, [(2, 2, cert_2), (2677, 1, cert_2677)]⟩
def cert_10711 : Cert := ⟨10711, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (17, 1, cert_17)]⟩
def cert_10723 : Cert := ⟨10723, 2, [(2, 1, cert_2), (3, 1, cert_3), (1787, 1, cert_1787)]⟩
def cert_10729 : Cert := ⟨10729, 7, [(2, 3, cert_2), (3, 2, cert_3), (149, 1, cert_149)]⟩
def cert_10733 : Cert := ⟨10733, 2, [(2, 2, cert_2), (2683, 1, cert_2683)]⟩
def cert_10739 : Cert := ⟨10739, 6, [(2, 1, cert_2), (7, 1, cert_7), (13, 1, cert_13), (59, 1, cert_59)]⟩
def cert_10753 : Cert := ⟨10753, 11, [(2, 9, cert_2), (3, 1, cert_3), (7, 1, cert_7)]⟩
def cert_10771 : Cert := ⟨10771, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (359, 1, cert_359)]⟩
def cert_10781 : Cert := ⟨10781, 10, [(2, 2, cert_2), (5, 1, cert_5), (7, 2, cert_7), (11, 1, cert_11)]⟩
def cert_10789 : Cert := ⟨10789, 2, [(2, 2, cert_2), (3, 1, cert_3), (29, 1, cert_29), (31, 1, cert_31)]⟩
def cert_10799 : Cert := ⟨10799, 19, [(2, 1, cert_2), (5399, 1, cert_5399)]⟩
def cert_10831 : Cert := ⟨10831, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 2, cert_19)]⟩
def cert_10837 : Cert := ⟨10837, 2, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (43, 1, cert_43)]⟩
def cert_10847 : Cert := ⟨10847, 5, [(2, 1, cert_2), (11, 1, cert_11), (17, 1, cert_17), (29, 1, cert_29)]⟩
def cert_10853 : Cert := ⟨10853, 2, [(2, 2, cert_2), (2713, 1, cert_2713)]⟩
def cert_10859 : Cert := ⟨10859, 2, [(2, 1, cert_2), (61, 1, cert_61), (89, 1, cert_89)]⟩
def cert_10861 : Cert := ⟨10861, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (181, 1, cert_181)]⟩
def cert_10867 : Cert := ⟨10867, 2, [(2, 1, cert_2), (3, 1, cert_3), (1811, 1, cert_1811)]⟩
def cert_10883 : Cert := ⟨10883, 2, [(2, 1, cert_2), (5441, 1, cert_5441)]⟩
def cert_10889 : Cert := ⟨10889, 3, [(2, 3, cert_2), (1361, 1, cert_1361)]⟩
def cert_10891 : Cert := ⟨10891, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (11, 2, cert_11)]⟩
def cert_10903 : Cert := ⟨10903, 3, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (79, 1, cert_79)]⟩
def cert_10909 : Cert := ⟨10909, 2, [(2, 2, cert_2), (3, 3, cert_3), (101, 1, cert_101)]⟩
def cert_10937 : Cert := ⟨10937, 3, [(2, 3, cert_2), (1367, 1, cert_1367)]⟩
def cert_10939 : Cert := ⟨10939, 3, [(2, 1, cert_2), (3, 1, cert_3), (1823, 1, cert_1823)]⟩
def cert_10949 : Cert := ⟨10949, 2, [(2, 2, cert_2), (7, 1, cert_7), (17, 1, cert_17), (23, 1, cert_23)]⟩
def cert_10957 : Cert := ⟨10957, 5, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (83, 1, cert_83)]⟩
def cert_10973 : Cert := ⟨10973, 2, [(2, 2, cert_2), (13, 1, cert_13), (211, 1, cert_211)]⟩
def cert_10979 : Cert := ⟨10979, 2, [(2, 1, cert_2), (11, 1, cert_11), (499, 1, cert_499)]⟩
def cert_10987 : Cert := ⟨10987, 2, [(2, 1, cert_2), (3, 1, cert_3), (1831, 1, cert_1831)]⟩
def cert_10993 : Cert := ⟨10993, 7, [(2, 4, cert_2), (3, 1, cert_3), (229, 1, cert_229)]⟩
def cert_11003 : Cert := ⟨11003, 2, [(2, 1, cert_2), (5501, 1, cert_5501)]⟩
def cert_11027 : Cert := ⟨11027, 2, [(2, 1, cert_2), (37, 1, cert_37), (149, 1, cert_149)]⟩
def cert_11047 : Cert := ⟨11047, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (263, 1, cert_263)]⟩
def cert_11057 : Cert := ⟨11057, 3, [(2, 4, cert_2), (691, 1, cert_691)]⟩
def cert_11059 : Cert := ⟨11059, 10, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (97, 1, cert_97)]⟩
def cert_11069 : Cert := ⟨11069, 2, [(2, 2, cert_2), (2767, 1, cert_2767)]⟩
def cert_11071 : Cert := ⟨11071, 3, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (41, 1, cert_41)]⟩
def cert_11083 : Cert := ⟨11083, 2, [(2, 1, cert_2), (3, 1, cert_3), (1847, 1, cert_1847)]⟩
def cert_11087 : Cert := ⟨11087, 5, [(2, 1, cert_2), (23, 1, cert_23), (241, 1, cert_241)]⟩
def cert_11093 : Cert := ⟨11093, 2, [(2, 2, cert_2), (47, 1, cert_47), (59, 1, cert_59)]⟩
def cert_11113 : Cert := ⟨11113, 13, [(2, 3, cert_2), (3, 1, cert_3), (463, 1, cert_463)]⟩
def cert_11117 : Cert := ⟨11117, 3, [(2, 2, cert_2), (7, 1, cert_7), (397, 1, cert_397)]⟩
def cert_11119 : Cert := ⟨11119, 3, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (109, 1, cert_109)]⟩
def cert_11131 : Cert := ⟨11131, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (53, 1, cert_53)]⟩
def cert_11149 : Cert := ⟨11149, 10, [(2, 2, cert_2), (3, 1, cert_3), (929, 1, cert_929)]⟩
def cert_11159 : Cert := ⟨11159, 7, [(2, 1, cert_2), (7, 1, cert_7), (797, 1, cert_797)]⟩
def cert_11161 : Cert := ⟨11161, 7, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (31, 1, cert_31)]⟩
def cert_11171 : Cert := ⟨11171, 2, [(2, 1, cert_2), (5, 1, cert_5), (1117, 1, cert_1117)]⟩
def cert_11173 : Cert := ⟨11173, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 2, cert_7), (19, 1, cert_19)]⟩
def cert_11177 : Cert := ⟨11177, 3, [(2, 3, cert_2), (11, 1, cert_11), (127, 1, cert_127)]⟩
def cert_11197 : Cert := ⟨11197, 2, [(2, 2, cert_2), (3, 2, cert_3), (311, 1, cert_311)]⟩
def cert_11213 : Cert := ⟨11213, 2, [(2, 2, cert_2), (2803, 1, cert_2803)]⟩
def cert_11239 : Cert := ⟨11239, 3, [(2, 1, cert_2), (3, 1, cert_3), (1873, 1, cert_1873)]⟩
def cert_11243 : Cert := ⟨11243, 5, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (73, 1, cert_73)]⟩
def cert_11251 : Cert := ⟨11251, 13, [(2, 1, cert_2), (3, 2, cert_3), (5, 4, cert_5)]⟩
def cert_11257 : Cert := ⟨11257, 10, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (67, 1, cert_67)]⟩
def cert_11261 : Cert := ⟨11261, 2, [(2, 2, cert_2), (5, 1, cert_5), (563, 1, cert_563)]⟩
def cert_11273 : Cert := ⟨11273, 3, [(2, 3, cert_2), (1409, 1, cert_1409)]⟩
def cert_11279 : Cert := ⟨11279, 7, [(2, 1, cert_2), (5639, 1, cert_5639)]⟩
def cert_11287 : Cert := ⟨11287, 3, [(2, 1, cert_2), (3, 3, cert_3), (11, 1, cert_11), (19, 1, cert_19)]⟩
def cert_11299 : Cert := ⟨11299, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (269, 1, cert_269)]⟩
def cert_11311 : Cert := ⟨11311, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (29, 1, cert_29)]⟩
def cert_11317 : Cert := ⟨11317, 2, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (41, 1, cert_41)]⟩
def cert_11321 : Cert := ⟨11321, 3, [(2, 3, cert_2), (5, 1, cert_5), (283, 1, cert_283)]⟩
def cert_11329 : Cert := ⟨11329, 7, [(2, 6, cert_2), (3, 1, cert_3), (59, 1, cert_59)]⟩
def cert_11351 : Cert := ⟨11351, 7, [(2, 1, cert_2), (5, 2, cert_5), (227, 1, cert_227)]⟩
def cert_11353 : Cert := ⟨11353, 7, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (43, 1, cert_43)]⟩
def cert_11369 : Cert := ⟨11369, 3, [(2, 3, cert_2), (7, 2, cert_7), (29, 1, cert_29)]⟩
def cert_11383 : Cert := ⟨11383, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (271, 1, cert_271)]⟩
def cert_11393 : Cert := ⟨11393, 3, [(2, 7, cert_2), (89, 1, cert_89)]⟩
def cert_11399 : Cert := ⟨11399, 11, [(2, 1, cert_2), (41, 1, cert_41), (139, 1, cert_139)]⟩
def cert_11411 : Cert := ⟨11411, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (163, 1, cert_163)]⟩
def cert_11423 : Cert := ⟨11423, 5, [(2, 1, cert_2), (5711, 1, cert_5711)]⟩
def cert_11437 : Cert := ⟨11437, 2, [(2, 2, cert_2), (3, 1, cert_3), (953, 1, cert_953)]⟩
def cert_11443 : Cert := ⟨11443, 2, [(2, 1, cert_2), (3, 1, cert_3), (1907, 1, cert_1907)]⟩
def cert_11447 : Cert := ⟨11447, 5, [(2, 1, cert_2), (59, 1, cert_59), (97, 1, cert_97)]⟩
def cert_11467 : Cert := ⟨11467, 5, [(2, 1, cert_2), (3, 2, cert_3), (7, 2, cert_7), (13, 1, cert_13)]⟩
def cert_11471 : Cert := ⟨11471, 11, [(2, 1, cert_2), (5, 1, cert_5), (31, 1, cert_31), (37, 1, cert_37)]⟩
def cert_11483 : Cert := ⟨11483, 2, [(2, 1, cert_2), (5741, 1, cert_5741)]⟩
def cert_11489 : Cert := ⟨11489, 3, [(2, 5, cert_2), (359, 1, cert_359)]⟩
def cert_11491 : Cert := ⟨11491, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (383, 1, cert_383)]⟩
def cert_11497 : Cert := ⟨11497, 7, [(2, 3, cert_2), (3, 1, cert_3), (479, 1, cert_479)]⟩
def cert_11503 : Cert := ⟨11503, 3, [(2, 1, cert_2), (3, 4, cert_3), (71, 1, cert_71)]⟩
def cert_11519 : Cert := ⟨11519, 7, [(2, 1, cert_2), (13, 1, cert_13), (443, 1, cert_443)]⟩
def cert_11527 : Cert := ⟨11527, 5, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (113, 1, cert_113)]⟩
def cert_11549 : Cert := ⟨11549, 2, [(2, 2, cert_2), (2887, 1, cert_2887)]⟩
def cert_11551 : Cert := ⟨11551, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_11579 : Cert := ⟨11579, 2, [(2, 1, cert_2), (7, 1, cert_7), (827, 1, cert_827)]⟩
def cert_11587 : Cert := ⟨11587, 2, [(2, 1, cert_2), (3, 1, cert_3), (1931, 1, cert_1931)]⟩
def cert_11593 : Cert := ⟨11593, 5, [(2, 3, cert_2), (3, 2, cert_3), (7, 1, cert_7), (23, 1, cert_23)]⟩
def cert_11597 : Cert := ⟨11597, 3, [(2, 2, cert_2), (13, 1, cert_13), (223, 1, cert_223)]⟩
def cert_11617 : Cert := ⟨11617, 10, [(2, 5, cert_2), (3, 1, cert_3), (11, 2, cert_11)]⟩
def cert_11621 : Cert := ⟨11621, 2, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (83, 1, cert_83)]⟩
def cert_11633 : Cert := ⟨11633, 3, [(2, 4, cert_2), (727, 1, cert_727)]⟩
def cert_11657 : Cert := ⟨11657, 3, [(2, 3, cert_2), (31, 1, cert_31), (47, 1, cert_47)]⟩
def cert_11677 : Cert := ⟨11677, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (139, 1, cert_139)]⟩
def cert_11681 : Cert := ⟨11681, 3, [(2, 5, cert_2), (5, 1, cert_5), (73, 1, cert_73)]⟩
def cert_11689 : Cert := ⟨11689, 7, [(2, 3, cert_2), (3, 1, cert_3), (487, 1, cert_487)]⟩
def cert_11699 : Cert := ⟨11699, 2, [(2, 1, cert_2), (5849, 1, cert_5849)]⟩
def cert_11701 : Cert := ⟨11701, 6, [(2, 2, cert_2), (3, 2, cert_3), (5, 2, cert_5), (13, 1, cert_13)]⟩
def cert_11717 : Cert := ⟨11717, 2, [(2, 2, cert_2), (29, 1, cert_29), (101, 1, cert_101)]⟩
def cert_11719 : Cert := ⟨11719, 6, [(2, 1, cert_2), (3, 3, cert_3), (7, 1, cert_7), (31, 1, cert_31)]⟩
def cert_11731 : Cert := ⟨11731, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (23, 1, cert_23)]⟩
def cert_11743 : Cert := ⟨11743, 3, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (103, 1, cert_103)]⟩
def cert_11777 : Cert := ⟨11777, 3, [(2, 9, cert_2), (23, 1, cert_23)]⟩
def cert_11779 : Cert := ⟨11779, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (151, 1, cert_151)]⟩
def cert_11783 : Cert := ⟨11783, 5, [(2, 1, cert_2), (43, 1, cert_43), (137, 1, cert_137)]⟩
def cert_11789 : Cert := ⟨11789, 2, [(2, 2, cert_2), (7, 1, cert_7), (421, 1, cert_421)]⟩
def cert_11801 : Cert := ⟨11801, 3, [(2, 3, cert_2), (5, 2, cert_5), (59, 1, cert_59)]⟩
def cert_11807 : Cert := ⟨11807, 5, [(2, 1, cert_2), (5903, 1, cert_5903)]⟩
def cert_11813 : Cert := ⟨11813, 2, [(2, 2, cert_2), (2953, 1, cert_2953)]⟩
def cert_11821 : Cert := ⟨11821, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (197, 1, cert_197)]⟩
def cert_11827 : Cert := ⟨11827, 2, [(2, 1, cert_2), (3, 4, cert_3), (73, 1, cert_73)]⟩
def cert_11831 : Cert := ⟨11831, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (13, 2, cert_13)]⟩
def cert_11833 : Cert := ⟨11833, 5, [(2, 3, cert_2), (3, 1, cert_3), (17, 1, cert_17), (29, 1, cert_29)]⟩
def cert_11839 : Cert := ⟨11839, 3, [(2, 1, cert_2), (3, 1, cert_3), (1973, 1, cert_1973)]⟩
def cert_11863 : Cert := ⟨11863, 3, [(2, 1, cert_2), (3, 2, cert_3), (659, 1, cert_659)]⟩
def cert_11867 : Cert := ⟨11867, 2, [(2, 1, cert_2), (17, 1, cert_17), (349, 1, cert_349)]⟩
def cert_11887 : Cert := ⟨11887, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (283, 1, cert_283)]⟩
def cert_11897 : Cert := ⟨11897, 3, [(2, 3, cert_2), (1487, 1, cert_1487)]⟩
def cert_11903 : Cert := ⟨11903, 5, [(2, 1, cert_2), (11, 1, cert_11), (541, 1, cert_541)]⟩
def cert_11909 : Cert := ⟨11909, 2, [(2, 2, cert_2), (13, 1, cert_13), (229, 1, cert_229)]⟩
def cert_11923 : Cert := ⟨11923, 5, [(2, 1, cert_2), (3, 1, cert_3), (1987, 1, cert_1987)]⟩
def cert_11927 : Cert := ⟨11927, 5, [(2, 1, cert_2), (67, 1, cert_67), (89, 1, cert_89)]⟩
def cert_11933 : Cert := ⟨11933, 2, [(2, 2, cert_2), (19, 1, cert_19), (157, 1, cert_157)]⟩
def cert_11939 : Cert := ⟨11939, 2, [(2, 1, cert_2), (47, 1, cert_47), (127, 1, cert_127)]⟩
def cert_11941 : Cert := ⟨11941, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (199, 1, cert_199)]⟩
def cert_11953 : Cert := ⟨11953, 5, [(2, 4, cert_2), (3, 2, cert_3), (83, 1, cert_83)]⟩
def cert_11959 : Cert := ⟨11959, 3, [(2, 1, cert_2), (3, 1, cert_3), (1993, 1, cert_1993)]⟩
def cert_11969 : Cert := ⟨11969, 3, [(2, 6, cert_2), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_11971 : Cert := ⟨11971, 10, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (19, 1, cert_19)]⟩
def cert_11981 : Cert := ⟨11981, 2, [(2, 2, cert_2), (5, 1, cert_5), (599, 1, cert_599)]⟩
def cert_11987 : Cert := ⟨11987, 2, [(2, 1, cert_2), (13, 1, cert_13), (461, 1, cert_461)]⟩
def cert_12007 : Cert := ⟨12007, 13, [(2, 1, cert_2), (3, 2, cert_3), (23, 1, cert_23), (29, 1, cert_29)]⟩
def cert_12011 : Cert := ⟨12011, 2, [(2, 1, cert_2), (5, 1, cert_5), (1201, 1, cert_1201)]⟩
def cert_12037 : Cert := ⟨12037, 5, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (59, 1, cert_59)]⟩
def cert_12041 : Cert := ⟨12041, 3, [(2, 3, cert_2), (5, 1, cert_5), (7, 1, cert_7), (43, 1, cert_43)]⟩
def cert_12043 : Cert := ⟨12043, 2, [(2, 1, cert_2), (3, 3, cert_3), (223, 1, cert_223)]⟩
def cert_12049 : Cert := ⟨12049, 13, [(2, 4, cert_2), (3, 1, cert_3), (251, 1, cert_251)]⟩
def cert_12071 : Cert := ⟨12071, 11, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (71, 1, cert_71)]⟩
def cert_12073 : Cert := ⟨12073, 7, [(2, 3, cert_2), (3, 1, cert_3), (503, 1, cert_503)]⟩
def cert_12097 : Cert := ⟨12097, 5, [(2, 6, cert_2), (3, 3, cert_3), (7, 1, cert_7)]⟩
def cert_12101 : Cert := ⟨12101, 3, [(2, 2, cert_2), (5, 2, cert_5), (11, 2, cert_11)]⟩
def cert_12107 : Cert := ⟨12107, 2, [(2, 1, cert_2), (6053, 1, cert_6053)]⟩
def cert_12109 : Cert := ⟨12109, 6, [(2, 2, cert_2), (3, 1, cert_3), (1009, 1, cert_1009)]⟩
def cert_12113 : Cert := ⟨12113, 3, [(2, 4, cert_2), (757, 1, cert_757)]⟩
def cert_12119 : Cert := ⟨12119, 7, [(2, 1, cert_2), (73, 1, cert_73), (83, 1, cert_83)]⟩
def cert_12143 : Cert := ⟨12143, 10, [(2, 1, cert_2), (13, 1, cert_13), (467, 1, cert_467)]⟩
def cert_12149 : Cert := ⟨12149, 2, [(2, 2, cert_2), (3037, 1, cert_3037)]⟩
def cert_12157 : Cert := ⟨12157, 2, [(2, 2, cert_2), (3, 1, cert_3), (1013, 1, cert_1013)]⟩
def cert_12161 : Cert := ⟨12161, 3, [(2, 7, cert_2), (5, 1, cert_5), (19, 1, cert_19)]⟩
def cert_12163 : Cert := ⟨12163, 5, [(2, 1, cert_2), (3, 1, cert_3), (2027, 1, cert_2027)]⟩
def cert_12197 : Cert := ⟨12197, 2, [(2, 2, cert_2), (3049, 1, cert_3049)]⟩
def cert_12203 : Cert := ⟨12203, 2, [(2, 1, cert_2), (6101, 1, cert_6101)]⟩
def cert_12211 : Cert := ⟨12211, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (37, 1, cert_37)]⟩
def cert_12227 : Cert := ⟨12227, 2, [(2, 1, cert_2), (6113, 1, cert_6113)]⟩
def cert_12239 : Cert := ⟨12239, 13, [(2, 1, cert_2), (29, 1, cert_29), (211, 1, cert_211)]⟩
def cert_12241 : Cert := ⟨12241, 7, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (17, 1, cert_17)]⟩
def cert_12251 : Cert := ⟨12251, 2, [(2, 1, cert_2), (5, 3, cert_5), (7, 2, cert_7)]⟩
def cert_12253 : Cert := ⟨12253, 2, [(2, 2, cert_2), (3, 1, cert_3), (1021, 1, cert_1021)]⟩
def cert_12263 : Cert := ⟨12263, 5, [(2, 1, cert_2), (6131, 1, cert_6131)]⟩
def cert_12269 : Cert := ⟨12269, 2, [(2, 2, cert_2), (3067, 1, cert_3067)]⟩
def cert_12277 : Cert := ⟨12277, 2, [(2, 2, cert_2), (3, 2, cert_3), (11, 1, cert_11), (31, 1, cert_31)]⟩
def cert_12281 : Cert := ⟨12281, 3, [(2, 3, cert_2), (5, 1, cert_5), (307, 1, cert_307)]⟩
def cert_12289 : Cert := ⟨12289, 11, [(2, 12, cert_2), (3, 1, cert_3)]⟩
def cert_12301 : Cert := ⟨12301, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (41, 1, cert_41)]⟩
def cert_12323 : Cert := ⟨12323, 2, [(2, 1, cert_2), (61, 1, cert_61), (101, 1, cert_101)]⟩
def cert_12329 : Cert := ⟨12329, 3, [(2, 3, cert_2), (23, 1, cert_23), (67, 1, cert_67)]⟩
def cert_12343 : Cert := ⟨12343, 7, [(2, 1, cert_2), (3, 1, cert_3), (11, 2, cert_11), (17, 1, cert_17)]⟩
def cert_12347 : Cert := ⟨12347, 2, [(2, 1, cert_2), (6173, 1, cert_6173)]⟩
def cert_12373 : Cert := ⟨12373, 2, [(2, 2, cert_2), (3, 1, cert_3), (1031, 1, cert_1031)]⟩
def cert_12377 : Cert := ⟨12377, 6, [(2, 3, cert_2), (7, 1, cert_7), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_12379 : Cert := ⟨12379, 2, [(2, 1, cert_2), (3, 1, cert_3), (2063, 1, cert_2063)]⟩
def cert_12391 : Cert := ⟨12391, 26, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (59, 1, cert_59)]⟩
def cert_12401 : Cert := ⟨12401, 3, [(2, 4, cert_2), (5, 2, cert_5), (31, 1, cert_31)]⟩
def cert_12409 : Cert := ⟨12409, 7, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (47, 1, cert_47)]⟩
def cert_12413 : Cert := ⟨12413, 2, [(2, 2, cert_2), (29, 1, cert_29), (107, 1, cert_107)]⟩
def cert_12421 : Cert := ⟨12421, 7, [(2, 2, cert_2), (3, 3, cert_3), (5, 1, cert_5), (23, 1, cert_23)]⟩
def cert_12433 : Cert := ⟨12433, 13, [(2, 4, cert_2), (3, 1, cert_3), (7, 1, cert_7), (37, 1, cert_37)]⟩
def cert_12437 : Cert := ⟨12437, 2, [(2, 2, cert_2), (3109, 1, cert_3109)]⟩
def cert_12451 : Cert := ⟨12451, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (83, 1, cert_83)]⟩
def cert_12457 : Cert := ⟨12457, 10, [(2, 3, cert_2), (3, 2, cert_3), (173, 1, cert_173)]⟩
def cert_12473 : Cert := ⟨12473, 3, [(2, 3, cert_2), (1559, 1, cert_1559)]⟩
def cert_12479 : Cert := ⟨12479, 23, [(2, 1, cert_2), (17, 1, cert_17), (367, 1, cert_367)]⟩
def cert_12487 : Cert := ⟨12487, 3, [(2, 1, cert_2), (3, 1, cert_3), (2081, 1, cert_2081)]⟩
def cert_12491 : Cert := ⟨12491, 2, [(2, 1, cert_2), (5, 1, cert_5), (1249, 1, cert_1249)]⟩
def cert_12497 : Cert := ⟨12497, 3, [(2, 4, cert_2), (11, 1, cert_11), (71, 1, cert_71)]⟩
def cert_12503 : Cert := ⟨12503, 5, [(2, 1, cert_2), (7, 1, cert_7), (19, 1, cert_19), (47, 1, cert_47)]⟩
def cert_12511 : Cert := ⟨12511, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (139, 1, cert_139)]⟩
def cert_12517 : Cert := ⟨12517, 6, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (149, 1, cert_149)]⟩
def cert_12527 : Cert := ⟨12527, 5, [(2, 1, cert_2), (6263, 1, cert_6263)]⟩
def cert_12539 : Cert := ⟨12539, 2, [(2, 1, cert_2), (6269, 1, cert_6269)]⟩
def cert_12541 : Cert := ⟨12541, 14, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (19, 1, cert_19)]⟩
def cert_12547 : Cert := ⟨12547, 2, [(2, 1, cert_2), (3, 2, cert_3), (17, 1, cert_17), (41, 1, cert_41)]⟩
def cert_12553 : Cert := ⟨12553, 5, [(2, 3, cert_2), (3, 1, cert_3), (523, 1, cert_523)]⟩
def cert_12569 : Cert := ⟨12569, 3, [(2, 3, cert_2), (1571, 1, cert_1571)]⟩
def cert_12577 : Cert := ⟨12577, 10, [(2, 5, cert_2), (3, 1, cert_3), (131, 1, cert_131)]⟩
def cert_12583 : Cert := ⟨12583, 5, [(2, 1, cert_2), (3, 3, cert_3), (233, 1, cert_233)]⟩
def cert_12589 : Cert := ⟨12589, 2, [(2, 2, cert_2), (3, 1, cert_3), (1049, 1, cert_1049)]⟩
def cert_12601 : Cert := ⟨12601, 11, [(2, 3, cert_2), (3, 2, cert_3), (5, 2, cert_5), (7, 1, cert_7)]⟩
def cert_12611 : Cert := ⟨12611, 2, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (97, 1, cert_97)]⟩
def cert_12613 : Cert := ⟨12613, 2, [(2, 2, cert_2), (3, 1, cert_3), (1051, 1, cert_1051)]⟩
def cert_12619 : Cert := ⟨12619, 2, [(2, 1, cert_2), (3, 2, cert_3), (701, 1, cert_701)]⟩
def cert_12637 : Cert := ⟨12637, 2, [(2, 2, cert_2), (3, 5, cert_3), (13, 1, cert_13)]⟩
def cert_12641 : Cert := ⟨12641, 3, [(2, 5, cert_2), (5, 1, cert_5), (79, 1, cert_79)]⟩
def cert_12647 : Cert := ⟨12647, 5, [(2, 1, cert_2), (6323, 1, cert_6323)]⟩
def cert_12653 : Cert := ⟨12653, 2, [(2, 2, cert_2), (3163, 1, cert_3163)]⟩
def cert_12659 : Cert := ⟨12659, 2, [(2, 1, cert_2), (6329, 1, cert_6329)]⟩
def cert_12671 : Cert := ⟨12671, 14, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (181, 1, cert_181)]⟩
def cert_12689 : Cert := ⟨12689, 3, [(2, 4, cert_2), (13, 1, cert_13), (61, 1, cert_61)]⟩
def cert_12697 : Cert := ⟨12697, 7, [(2, 3, cert_2), (3, 1, cert_3), (23, 2, cert_23)]⟩
def cert_12703 : Cert := ⟨12703, 3, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (73, 1, cert_73)]⟩
def cert_12713 : Cert := ⟨12713, 3, [(2, 3, cert_2), (7, 1, cert_7), (227, 1, cert_227)]⟩
def cert_12721 : Cert := ⟨12721, 13, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (53, 1, cert_53)]⟩
def cert_12739 : Cert := ⟨12739, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (193, 1, cert_193)]⟩
def cert_12743 : Cert := ⟨12743, 5, [(2, 1, cert_2), (23, 1, cert_23), (277, 1, cert_277)]⟩
def cert_12757 : Cert := ⟨12757, 2, [(2, 2, cert_2), (3, 1, cert_3), (1063, 1, cert_1063)]⟩
def cert_12763 : Cert := ⟨12763, 2, [(2, 1, cert_2), (3, 2, cert_3), (709, 1, cert_709)]⟩
def cert_12781 : Cert := ⟨12781, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (71, 1, cert_71)]⟩
def cert_12791 : Cert := ⟨12791, 7, [(2, 1, cert_2), (5, 1, cert_5), (1279, 1, cert_1279)]⟩
def cert_12799 : Cert := ⟨12799, 13, [(2, 1, cert_2), (3, 4, cert_3), (79, 1, cert_79)]⟩
def cert_12809 : Cert := ⟨12809, 3, [(2, 3, cert_2), (1601, 1, cert_1601)]⟩
def cert_12821 : Cert := ⟨12821, 2, [(2, 2, cert_2), (5, 1, cert_5), (641, 1, cert_641)]⟩
def cert_12823 : Cert := ⟨12823, 3, [(2, 1, cert_2), (3, 1, cert_3), (2137, 1, cert_2137)]⟩
def cert_12829 : Cert := ⟨12829, 2, [(2, 2, cert_2), (3, 1, cert_3), (1069, 1, cert_1069)]⟩
def cert_12841 : Cert := ⟨12841, 21, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (107, 1, cert_107)]⟩
def cert_12853 : Cert := ⟨12853, 5, [(2, 2, cert_2), (3, 3, cert_3), (7, 1, cert_7), (17, 1, cert_17)]⟩
def cert_12889 : Cert := ⟨12889, 13, [(2, 3, cert_2), (3, 2, cert_3), (179, 1, cert_179)]⟩
def cert_12893 : Cert := ⟨12893, 3, [(2, 2, cert_2), (11, 1, cert_11), (293, 1, cert_293)]⟩
def cert_12899 : Cert := ⟨12899, 2, [(2, 1, cert_2), (6449, 1, cert_6449)]⟩
def cert_12907 : Cert := ⟨12907, 2, [(2, 1, cert_2), (3, 3, cert_3), (239, 1, cert_239)]⟩
def cert_12911 : Cert := ⟨12911, 23, [(2, 1, cert_2), (5, 1, cert_5), (1291, 1, cert_1291)]⟩
def cert_12917 : Cert := ⟨12917, 2, [(2, 2, cert_2), (3229, 1, cert_3229)]⟩
def cert_12919 : Cert := ⟨12919, 6, [(2, 1, cert_2), (3, 1, cert_3), (2153, 1, cert_2153)]⟩
def cert_12923 : Cert := ⟨12923, 2, [(2, 1, cert_2), (7, 1, cert_7), (13, 1, cert_13), (71, 1, cert_71)]⟩
def cert_12941 : Cert := ⟨12941, 2, [(2, 2, cert_2), (5, 1, cert_5), (647, 1, cert_647)]⟩
def cert_12953 : Cert := ⟨12953, 3, [(2, 3, cert_2), (1619, 1, cert_1619)]⟩
def cert_12959 : Cert := ⟨12959, 7, [(2, 1, cert_2), (11, 1, cert_11), (19, 1, cert_19), (31, 1, cert_31)]⟩
def cert_12967 : Cert := ⟨12967, 3, [(2, 1, cert_2), (3, 1, cert_3), (2161, 1, cert_2161)]⟩
def cert_12973 : Cert := ⟨12973, 14, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (47, 1, cert_47)]⟩
def cert_12979 : Cert := ⟨12979, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (103, 1, cert_103)]⟩
def cert_12983 : Cert := ⟨12983, 5, [(2, 1, cert_2), (6491, 1, cert_6491)]⟩
def cert_13001 : Cert := ⟨13001, 3, [(2, 3, cert_2), (5, 3, cert_5), (13, 1, cert_13)]⟩
def cert_13003 : Cert := ⟨13003, 5, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (197, 1, cert_197)]⟩
def cert_13007 : Cert := ⟨13007, 5, [(2, 1, cert_2), (7, 1, cert_7), (929, 1, cert_929)]⟩
def cert_13009 : Cert := ⟨13009, 7, [(2, 4, cert_2), (3, 1, cert_3), (271, 1, cert_271)]⟩
def cert_13033 : Cert := ⟨13033, 5, [(2, 3, cert_2), (3, 2, cert_3), (181, 1, cert_181)]⟩
def cert_13037 : Cert := ⟨13037, 2, [(2, 2, cert_2), (3259, 1, cert_3259)]⟩
def cert_13043 : Cert := ⟨13043, 2, [(2, 1, cert_2), (6521, 1, cert_6521)]⟩
def cert_13049 : Cert := ⟨13049, 3, [(2, 3, cert_2), (7, 1, cert_7), (233, 1, cert_233)]⟩
def cert_13063 : Cert := ⟨13063, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (311, 1, cert_311)]⟩
def cert_13093 : Cert := ⟨13093, 6, [(2, 2, cert_2), (3, 1, cert_3), (1091, 1, cert_1091)]⟩
def cert_13099 : Cert := ⟨13099, 3, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (59, 1, cert_59)]⟩
def cert_13103 : Cert := ⟨13103, 5, [(2, 1, cert_2), (6551, 1, cert_6551)]⟩
def cert_13109 : Cert := ⟨13109, 2, [(2, 2, cert_2), (29, 1, cert_29), (113, 1, cert_113)]⟩
def cert_13121 : Cert := ⟨13121, 7, [(2, 6, cert_2), (5, 1, cert_5), (41, 1, cert_41)]⟩
def cert_13127 : Cert := ⟨13127, 5, [(2, 1, cert_2), (6563, 1, cert_6563)]⟩
def cert_13147 : Cert := ⟨13147, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (313, 1, cert_313)]⟩
def cert_13151 : Cert := ⟨13151, 13, [(2, 1, cert_2), (5, 2, cert_5), (263, 1, cert_263)]⟩
def cert_13159 : Cert := ⟨13159, 3, [(2, 1, cert_2), (3, 2, cert_3), (17, 1, cert_17), (43, 1, cert_43)]⟩
def cert_13163 : Cert := ⟨13163, 2, [(2, 1, cert_2), (6581, 1, cert_6581)]⟩
def cert_13171 : Cert := ⟨13171, 11, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (439, 1, cert_439)]⟩
def cert_13177 : Cert := ⟨13177, 5, [(2, 3, cert_2), (3, 3, cert_3), (61, 1, cert_61)]⟩
def cert_13183 : Cert := ⟨13183, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 3, cert_13)]⟩
def cert_13187 : Cert := ⟨13187, 2, [(2, 1, cert_2), (19, 1, cert_19), (347, 1, cert_347)]⟩
def cert_13217 : Cert := ⟨13217, 3, [(2, 5, cert_2), (7, 1, cert_7), (59, 1, cert_59)]⟩
def cert_13219 : Cert := ⟨13219, 3, [(2, 1, cert_2), (3, 1, cert_3), (2203, 1, cert_2203)]⟩
def cert_13229 : Cert := ⟨13229, 2, [(2, 2, cert_2), (3307, 1, cert_3307)]⟩
def cert_13241 : Cert := ⟨13241, 3, [(2, 3, cert_2), (5, 1, cert_5), (331, 1, cert_331)]⟩
def cert_13249 : Cert := ⟨13249, 7, [(2, 6, cert_2), (3, 2, cert_3), (23, 1, cert_23)]⟩
def cert_13259 : Cert := ⟨13259, 6, [(2, 1, cert_2), (7, 1, cert_7), (947, 1, cert_947)]⟩
def cert_13267 : Cert := ⟨13267, 3, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (67, 1, cert_67)]⟩
def cert_13291 : Cert := ⟨13291, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (443, 1, cert_443)]⟩
def cert_13297 : Cert := ⟨13297, 5, [(2, 4, cert_2), (3, 1, cert_3), (277, 1, cert_277)]⟩
def cert_13309 : Cert := ⟨13309, 6, [(2, 2, cert_2), (3, 1, cert_3), (1109, 1, cert_1109)]⟩
def cert_13313 : Cert := ⟨13313, 3, [(2, 10, cert_2), (13, 1, cert_13)]⟩
def cert_13327 : Cert := ⟨13327, 3, [(2, 1, cert_2), (3, 1, cert_3), (2221, 1, cert_2221)]⟩
def cert_13331 : Cert := ⟨13331, 2, [(2, 1, cert_2), (5, 1, cert_5), (31, 1, cert_31), (43, 1, cert_43)]⟩
def cert_13337 : Cert := ⟨13337, 3, [(2, 3, cert_2), (1667, 1, cert_1667)]⟩
def cert_13339 : Cert := ⟨13339, 2, [(2, 1, cert_2), (3, 3, cert_3), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_13367 : Cert := ⟨13367, 5, [(2, 1, cert_2), (41, 1, cert_41), (163, 1, cert_163)]⟩
def cert_13381 : Cert := ⟨13381, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (223, 1, cert_223)]⟩
def cert_13397 : Cert := ⟨13397, 2, [(2, 2, cert_2), (17, 1, cert_17), (197, 1, cert_197)]⟩
def cert_13399 : Cert := ⟨13399, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (29, 1, cert_29)]⟩
def cert_13411 : Cert := ⟨13411, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (149, 1, cert_149)]⟩
def cert_13417 : Cert := ⟨13417, 5, [(2, 3, cert_2), (3, 1, cert_3), (13, 1, cert_13), (43, 1, cert_43)]⟩
def cert_13421 : Cert := ⟨13421, 10, [(2, 2, cert_2), (5, 1, cert_5), (11, 1, cert_11), (61, 1, cert_61)]⟩
def cert_13441 : Cert := ⟨13441, 11, [(2, 7, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7)]⟩
def cert_13451 : Cert := ⟨13451, 2, [(2, 1, cert_2), (5, 2, cert_5), (269, 1, cert_269)]⟩
def cert_13457 : Cert := ⟨13457, 3, [(2, 4, cert_2), (29, 2, cert_29)]⟩
def cert_13463 : Cert := ⟨13463, 5, [(2, 1, cert_2), (53, 1, cert_53), (127, 1, cert_127)]⟩
def cert_13469 : Cert := ⟨13469, 2, [(2, 2, cert_2), (7, 1, cert_7), (13, 1, cert_13), (37, 1, cert_37)]⟩
def cert_13477 : Cert := ⟨13477, 2, [(2, 2, cert_2), (3, 1, cert_3), (1123, 1, cert_1123)]⟩
def cert_13487 : Cert := ⟨13487, 5, [(2, 1, cert_2), (11, 1, cert_11), (613, 1, cert_613)]⟩
def cert_13499 : Cert := ⟨13499, 6, [(2, 1, cert_2), (17, 1, cert_17), (397, 1, cert_397)]⟩
def cert_13513 : Cert := ⟨13513, 5, [(2, 3, cert_2), (3, 1, cert_3), (563, 1, cert_563)]⟩
def cert_13523 : Cert := ⟨13523, 2, [(2, 1, cert_2), (6761, 1, cert_6761)]⟩
def cert_13537 : Cert := ⟨13537, 7, [(2, 5, cert_2), (3, 2, cert_3), (47, 1, cert_47)]⟩
def cert_13553 : Cert := ⟨13553, 3, [(2, 4, cert_2), (7, 1, cert_7), (11, 2, cert_11)]⟩
def cert_13567 : Cert := ⟨13567, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_13577 : Cert := ⟨13577, 3, [(2, 3, cert_2), (1697, 1, cert_1697)]⟩
def cert_13591 : Cert := ⟨13591, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (151, 1, cert_151)]⟩
def cert_13597 : Cert := ⟨13597, 5, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (103, 1, cert_103)]⟩
def cert_13613 : Cert := ⟨13613, 2, [(2, 2, cert_2), (41, 1, cert_41), (83, 1, cert_83)]⟩
def cert_13619 : Cert := ⟨13619, 2, [(2, 1, cert_2), (11, 1, cert_11), (619, 1, cert_619)]⟩
def cert_13627 : Cert := ⟨13627, 2, [(2, 1, cert_2), (3, 2, cert_3), (757, 1, cert_757)]⟩
def cert_13633 : Cert := ⟨13633, 5, [(2, 6, cert_2), (3, 1, cert_3), (71, 1, cert_71)]⟩
def cert_13649 : Cert := ⟨13649, 3, [(2, 4, cert_2), (853, 1, cert_853)]⟩
def cert_13669 : Cert := ⟨13669, 6, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (67, 1, cert_67)]⟩
def cert_13679 : Cert := ⟨13679, 7, [(2, 1, cert_2), (7, 1, cert_7), (977, 1, cert_977)]⟩
def cert_13681 : Cert := ⟨13681, 22, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (19, 1, cert_19)]⟩
def cert_13687 : Cert := ⟨13687, 3, [(2, 1, cert_2), (3, 1, cert_3), (2281, 1, cert_2281)]⟩
def cert_13691 : Cert := ⟨13691, 2, [(2, 1, cert_2), (5, 1, cert_5), (37, 2, cert_37)]⟩
def cert_13693 : Cert := ⟨13693, 6, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (163, 1, cert_163)]⟩
def cert_13697 : Cert := ⟨13697, 3, [(2, 7, cert_2), (107, 1, cert_107)]⟩
def cert_13709 : Cert := ⟨13709, 2, [(2, 2, cert_2), (23, 1, cert_23), (149, 1, cert_149)]⟩
def cert_13711 : Cert := ⟨13711, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (457, 1, cert_457)]⟩
def cert_13721 : Cert := ⟨13721, 3, [(2, 3, cert_2), (5, 1, cert_5), (7, 3, cert_7)]⟩
def cert_13723 : Cert := ⟨13723, 2, [(2, 1, cert_2), (3, 1, cert_3), (2287, 1, cert_2287)]⟩
def cert_13729 : Cert := ⟨13729, 23, [(2, 5, cert_2), (3, 1, cert_3), (11, 1, cert_11), (13, 1, cert_13)]⟩
def cert_13751 : Cert := ⟨13751, 11, [(2, 1, cert_2), (5, 4, cert_5), (11, 1, cert_11)]⟩
def cert_13757 : Cert := ⟨13757, 2, [(2, 2, cert_2), (19, 1, cert_19), (181, 1, cert_181)]⟩
def cert_13759 : Cert := ⟨13759, 6, [(2, 1, cert_2), (3, 1, cert_3), (2293, 1, cert_2293)]⟩
def cert_13763 : Cert := ⟨13763, 2, [(2, 1, cert_2), (7, 1, cert_7), (983, 1, cert_983)]⟩
def cert_13781 : Cert := ⟨13781, 7, [(2, 2, cert_2), (5, 1, cert_5), (13, 1, cert_13), (53, 1, cert_53)]⟩
def cert_13789 : Cert := ⟨13789, 7, [(2, 2, cert_2), (3, 2, cert_3), (383, 1, cert_383)]⟩
def cert_13799 : Cert := ⟨13799, 7, [(2, 1, cert_2), (6899, 1, cert_6899)]⟩
def cert_13807 : Cert := ⟨13807, 5, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (59, 1, cert_59)]⟩
def cert_13829 : Cert := ⟨13829, 2, [(2, 2, cert_2), (3457, 1, cert_3457)]⟩
def cert_13831 : Cert := ⟨13831, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (461, 1, cert_461)]⟩
def cert_13841 : Cert := ⟨13841, 6, [(2, 4, cert_2), (5, 1, cert_5), (173, 1, cert_173)]⟩
def cert_13859 : Cert := ⟨13859, 2, [(2, 1, cert_2), (13, 2, cert_13), (41, 1, cert_41)]⟩
def cert_13873 : Cert := ⟨13873, 5, [(2, 4, cert_2), (3, 1, cert_3), (17, 2, cert_17)]⟩
def cert_13877 : Cert := ⟨13877, 2, [(2, 2, cert_2), (3469, 1, cert_3469)]⟩
def cert_13879 : Cert := ⟨13879, 6, [(2, 1, cert_2), (3, 3, cert_3), (257, 1, cert_257)]⟩
def cert_13883 : Cert := ⟨13883, 2, [(2, 1, cert_2), (11, 1, cert_11), (631, 1, cert_631)]⟩
def cert_13901 : Cert := ⟨13901, 2, [(2, 2, cert_2), (5, 2, cert_5), (139, 1, cert_139)]⟩
def cert_13903 : Cert := ⟨13903, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (331, 1, cert_331)]⟩
def cert_13907 : Cert := ⟨13907, 2, [(2, 1, cert_2), (17, 1, cert_17), (409, 1, cert_409)]⟩
def cert_13913 : Cert := ⟨13913, 3, [(2, 3, cert_2), (37, 1, cert_37), (47, 1, cert_47)]⟩
def cert_13921 : Cert := ⟨13921, 7, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (29, 1, cert_29)]⟩
def cert_13931 : Cert := ⟨13931, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (199, 1, cert_199)]⟩
def cert_13933 : Cert := ⟨13933, 2, [(2, 2, cert_2), (3, 4, cert_3), (43, 1, cert_43)]⟩
def cert_13963 : Cert := ⟨13963, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (179, 1, cert_179)]⟩
def cert_13967 : Cert := ⟨13967, 5, [(2, 1, cert_2), (6983, 1, cert_6983)]⟩
def cert_13997 : Cert := ⟨13997, 2, [(2, 2, cert_2), (3499, 1, cert_3499)]⟩
def cert_13999 : Cert := ⟨13999, 3, [(2, 1, cert_2), (3, 1, cert_3), (2333, 1, cert_2333)]⟩
def cert_14009 : Cert := ⟨14009, 3, [(2, 3, cert_2), (17, 1, cert_17), (103, 1, cert_103)]⟩
def cert_14011 : Cert := ⟨14011, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (467, 1, cert_467)]⟩
def cert_14029 : Cert := ⟨14029, 6, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (167, 1, cert_167)]⟩
def cert_14033 : Cert := ⟨14033, 3, [(2, 4, cert_2), (877, 1, cert_877)]⟩
def cert_14051 : Cert := ⟨14051, 2, [(2, 1, cert_2), (5, 2, cert_5), (281, 1, cert_281)]⟩
def cert_14057 : Cert := ⟨14057, 3, [(2, 3, cert_2), (7, 1, cert_7), (251, 1, cert_251)]⟩
def cert_14071 : Cert := ⟨14071, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (67, 1, cert_67)]⟩
def cert_14081 : Cert := ⟨14081, 3, [(2, 8, cert_2), (5, 1, cert_5), (11, 1, cert_11)]⟩
def cert_14083 : Cert := ⟨14083, 3, [(2, 1, cert_2), (3, 1, cert_3), (2347, 1, cert_2347)]⟩
def cert_14087 : Cert := ⟨14087, 5, [(2, 1, cert_2), (7043, 1, cert_7043)]⟩
def cert_14107 : Cert := ⟨14107, 2, [(2, 1, cert_2), (3, 1, cert_3), (2351, 1, cert_2351)]⟩
def cert_14143 : Cert := ⟨14143, 3, [(2, 1, cert_2), (3, 1, cert_3), (2357, 1, cert_2357)]⟩
def cert_14149 : Cert := ⟨14149, 6, [(2, 2, cert_2), (3, 3, cert_3), (131, 1, cert_131)]⟩
def cert_14153 : Cert := ⟨14153, 3, [(2, 3, cert_2), (29, 1, cert_29), (61, 1, cert_61)]⟩
def cert_14159 : Cert := ⟨14159, 13, [(2, 1, cert_2), (7079, 1, cert_7079)]⟩
def cert_14173 : Cert := ⟨14173, 2, [(2, 2, cert_2), (3, 1, cert_3), (1181, 1, cert_1181)]⟩
def cert_14177 : Cert := ⟨14177, 3, [(2, 5, cert_2), (443, 1, cert_443)]⟩
def cert_14197 : Cert := ⟨14197, 11, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 2, cert_13)]⟩
def cert_14207 : Cert := ⟨14207, 5, [(2, 1, cert_2), (7103, 1, cert_7103)]⟩
def cert_14221 : Cert := ⟨14221, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (79, 1, cert_79)]⟩
def cert_14243 : Cert := ⟨14243, 2, [(2, 1, cert_2), (7121, 1, cert_7121)]⟩
def cert_14249 : Cert := ⟨14249, 3, [(2, 3, cert_2), (13, 1, cert_13), (137, 1, cert_137)]⟩
def cert_14251 : Cert := ⟨14251, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 3, cert_5), (19, 1, cert_19)]⟩
def cert_14281 : Cert := ⟨14281, 19, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (17, 1, cert_17)]⟩
def cert_14293 : Cert := ⟨14293, 6, [(2, 2, cert_2), (3, 2, cert_3), (397, 1, cert_397)]⟩
def cert_14303 : Cert := ⟨14303, 5, [(2, 1, cert_2), (7151, 1, cert_7151)]⟩
def cert_14321 : Cert := ⟨14321, 3, [(2, 4, cert_2), (5, 1, cert_5), (179, 1, cert_179)]⟩
def cert_14323 : Cert := ⟨14323, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (31, 1, cert_31)]⟩
def cert_14327 : Cert := ⟨14327, 5, [(2, 1, cert_2), (13, 1, cert_13), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_14341 : Cert := ⟨14341, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (239, 1, cert_239)]⟩
def cert_14347 : Cert := ⟨14347, 3, [(2, 1, cert_2), (3, 2, cert_3), (797, 1, cert_797)]⟩
def cert_14369 : Cert := ⟨14369, 3, [(2, 5, cert_2), (449, 1, cert_449)]⟩
def cert_14387 : Cert := ⟨14387, 2, [(2, 1, cert_2), (7193, 1, cert_7193)]⟩
def cert_14389 : Cert := ⟨14389, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (109, 1, cert_109)]⟩
def cert_14401 : Cert := ⟨14401, 11, [(2, 6, cert_2), (3, 2, cert_3), (5, 2, cert_5)]⟩
def cert_14407 : Cert := ⟨14407, 19, [(2, 1, cert_2), (3, 1, cert_3), (7, 4, cert_7)]⟩
def cert_14411 : Cert := ⟨14411, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (131, 1, cert_131)]⟩
def cert_14419 : Cert := ⟨14419, 2, [(2, 1, cert_2), (3, 4, cert_3), (89, 1, cert_89)]⟩
def cert_14423 : Cert := ⟨14423, 5, [(2, 1, cert_2), (7211, 1, cert_7211)]⟩
def cert_14431 : Cert := ⟨14431, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (37, 1, cert_37)]⟩
def cert_14437 : Cert := ⟨14437, 5, [(2, 2, cert_2), (3, 2, cert_3), (401, 1, cert_401)]⟩
def cert_14447 : Cert := ⟨14447, 5, [(2, 1, cert_2), (31, 1, cert_31), (233, 1, cert_233)]⟩
def cert_14449 : Cert := ⟨14449, 22, [(2, 4, cert_2), (3, 1, cert_3), (7, 1, cert_7), (43, 1, cert_43)]⟩
def cert_14461 : Cert := ⟨14461, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (241, 1, cert_241)]⟩
def cert_14479 : Cert := ⟨14479, 3, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (127, 1, cert_127)]⟩
def cert_14489 : Cert := ⟨14489, 3, [(2, 3, cert_2), (1811, 1, cert_1811)]⟩
def cert_14503 : Cert := ⟨14503, 3, [(2, 1, cert_2), (3, 1, cert_3), (2417, 1, cert_2417)]⟩
def cert_14519 : Cert := ⟨14519, 13, [(2, 1, cert_2), (7, 1, cert_7), (17, 1, cert_17), (61, 1, cert_61)]⟩
def cert_14533 : Cert := ⟨14533, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (173, 1, cert_173)]⟩
def cert_14537 : Cert := ⟨14537, 3, [(2, 3, cert_2), (23, 1, cert_23), (79, 1, cert_79)]⟩
def cert_14543 : Cert := ⟨14543, 5, [(2, 1, cert_2), (11, 1, cert_11), (661, 1, cert_661)]⟩
def cert_14549 : Cert := ⟨14549, 2, [(2, 2, cert_2), (3637, 1, cert_3637)]⟩
def cert_14551 : Cert := ⟨14551, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (97, 1, cert_97)]⟩
def cert_14557 : Cert := ⟨14557, 2, [(2, 2, cert_2), (3, 1, cert_3), (1213, 1, cert_1213)]⟩
def cert_14561 : Cert := ⟨14561, 6, [(2, 5, cert_2), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_14563 : Cert := ⟨14563, 3, [(2, 1, cert_2), (3, 2, cert_3), (809, 1, cert_809)]⟩
def cert_14591 : Cert := ⟨14591, 11, [(2, 1, cert_2), (5, 1, cert_5), (1459, 1, cert_1459)]⟩
def cert_14593 : Cert := ⟨14593, 5, [(2, 8, cert_2), (3, 1, cert_3), (19, 1, cert_19)]⟩
def cert_14621 : Cert := ⟨14621, 2, [(2, 2, cert_2), (5, 1, cert_5), (17, 1, cert_17), (43, 1, cert_43)]⟩
def cert_14627 : Cert := ⟨14627, 2, [(2, 1, cert_2), (71, 1, cert_71), (103, 1, cert_103)]⟩
def cert_14629 : Cert := ⟨14629, 2, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (53, 1, cert_53)]⟩
def cert_14633 : Cert := ⟨14633, 3, [(2, 3, cert_2), (31, 1, cert_31), (59, 1, cert_59)]⟩
def cert_14639 : Cert := ⟨14639, 11, [(2, 1, cert_2), (13, 1, cert_13), (563, 1, cert_563)]⟩
def cert_14653 : Cert := ⟨14653, 2, [(2, 2, cert_2), (3, 2, cert_3), (11, 1, cert_11), (37, 1, cert_37)]⟩
def cert_14657 : Cert := ⟨14657, 3, [(2, 6, cert_2), (229, 1, cert_229)]⟩
def cert_14669 : Cert := ⟨14669, 2, [(2, 2, cert_2), (19, 1, cert_19), (193, 1, cert_193)]⟩
def cert_14683 : Cert := ⟨14683, 3, [(2, 1, cert_2), (3, 1, cert_3), (2447, 1, cert_2447)]⟩
def cert_14699 : Cert := ⟨14699, 2, [(2, 1, cert_2), (7349, 1, cert_7349)]⟩
def cert_14713 : Cert := ⟨14713, 5, [(2, 3, cert_2), (3, 1, cert_3), (613, 1, cert_613)]⟩
def cert_14717 : Cert := ⟨14717, 2, [(2, 2, cert_2), (13, 1, cert_13), (283, 1, cert_283)]⟩
def cert_14723 : Cert := ⟨14723, 2, [(2, 1, cert_2), (17, 1, cert_17), (433, 1, cert_433)]⟩
def cert_14731 : Cert := ⟨14731, 10, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (491, 1, cert_491)]⟩
def cert_14737 : Cert := ⟨14737, 10, [(2, 4, cert_2), (3, 1, cert_3), (307, 1, cert_307)]⟩
def cert_14741 : Cert := ⟨14741, 2, [(2, 2, cert_2), (5, 1, cert_5), (11, 1, cert_11), (67, 1, cert_67)]⟩
def cert_14747 : Cert := ⟨14747, 2, [(2, 1, cert_2), (73, 1, cert_73), (101, 1, cert_101)]⟩
def cert_14753 : Cert := ⟨14753, 3, [(2, 5, cert_2), (461, 1, cert_461)]⟩
def cert_14759 : Cert := ⟨14759, 17, [(2, 1, cert_2), (47, 1, cert_47), (157, 1, cert_157)]⟩
def cert_14767 : Cert := ⟨14767, 3, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (107, 1, cert_107)]⟩
def cert_14771 : Cert := ⟨14771, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (211, 1, cert_211)]⟩
def cert_14779 : Cert := ⟨14779, 3, [(2, 1, cert_2), (3, 2, cert_3), (821, 1, cert_821)]⟩
def cert_14783 : Cert := ⟨14783, 5, [(2, 1, cert_2), (19, 1, cert_19), (389, 1, cert_389)]⟩
def cert_14797 : Cert := ⟨14797, 2, [(2, 2, cert_2), (3, 3, cert_3), (137, 1, cert_137)]⟩
def cert_14813 : Cert := ⟨14813, 2, [(2, 2, cert_2), (7, 1, cert_7), (23, 2, cert_23)]⟩
def cert_14821 : Cert := ⟨14821, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_14827 : Cert := ⟨14827, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (353, 1, cert_353)]⟩
def cert_14831 : Cert := ⟨14831, 11, [(2, 1, cert_2), (5, 1, cert_5), (1483, 1, cert_1483)]⟩
def cert_14843 : Cert := ⟨14843, 2, [(2, 1, cert_2), (41, 1, cert_41), (181, 1, cert_181)]⟩
def cert_14851 : Cert := ⟨14851, 2, [(2, 1, cert_2), (3, 3, cert_3), (5, 2, cert_5), (11, 1, cert_11)]⟩
def cert_14867 : Cert := ⟨14867, 2, [(2, 1, cert_2), (7433, 1, cert_7433)]⟩
def cert_14869 : Cert := ⟨14869, 2, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (59, 1, cert_59)]⟩
def cert_14879 : Cert := ⟨14879, 7, [(2, 1, cert_2), (43, 1, cert_43), (173, 1, cert_173)]⟩
def cert_14887 : Cert := ⟨14887, 3, [(2, 1, cert_2), (3, 2, cert_3), (827, 1, cert_827)]⟩
def cert_14891 : Cert := ⟨14891, 2, [(2, 1, cert_2), (5, 1, cert_5), (1489, 1, cert_1489)]⟩
def cert_14897 : Cert := ⟨14897, 3, [(2, 4, cert_2), (7, 2, cert_7), (19, 1, cert_19)]⟩
def cert_14923 : Cert := ⟨14923, 2, [(2, 1, cert_2), (3, 2, cert_3), (829, 1, cert_829)]⟩
def cert_14929 : Cert := ⟨14929, 7, [(2, 4, cert_2), (3, 1, cert_3), (311, 1, cert_311)]⟩
def cert_14939 : Cert := ⟨14939, 2, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (97, 1, cert_97)]⟩
def cert_14947 : Cert := ⟨14947, 2, [(2, 1, cert_2), (3, 1, cert_3), (47, 1, cert_47), (53, 1, cert_53)]⟩
def cert_14951 : Cert := ⟨14951, 19, [(2, 1, cert_2), (5, 2, cert_5), (13, 1, cert_13), (23, 1, cert_23)]⟩
def cert_14957 : Cert := ⟨14957, 2, [(2, 2, cert_2), (3739, 1, cert_3739)]⟩
def cert_14969 : Cert := ⟨14969, 3, [(2, 3, cert_2), (1871, 1, cert_1871)]⟩
def cert_14983 : Cert := ⟨14983, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (227, 1, cert_227)]⟩
def cert_15013 : Cert := ⟨15013, 2, [(2, 2, cert_2), (3, 3, cert_3), (139, 1, cert_139)]⟩
def cert_15017 : Cert := ⟨15017, 3, [(2, 3, cert_2), (1877, 1, cert_1877)]⟩
def cert_15031 : Cert := ⟨15031, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (167, 1, cert_167)]⟩
def cert_15053 : Cert := ⟨15053, 2, [(2, 2, cert_2), (53, 1, cert_53), (71, 1, cert_71)]⟩
def cert_15061 : Cert := ⟨15061, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (251, 1, cert_251)]⟩
def cert_15073 : Cert := ⟨15073, 5, [(2, 5, cert_2), (3, 1, cert_3), (157, 1, cert_157)]⟩
def cert_15077 : Cert := ⟨15077, 2, [(2, 2, cert_2), (3769, 1, cert_3769)]⟩
def cert_15083 : Cert := ⟨15083, 2, [(2, 1, cert_2), (7541, 1, cert_7541)]⟩
def cert_15091 : Cert := ⟨15091, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (503, 1, cert_503)]⟩
def cert_15101 : Cert := ⟨15101, 2, [(2, 2, cert_2), (5, 2, cert_5), (151, 1, cert_151)]⟩
def cert_15107 : Cert := ⟨15107, 2, [(2, 1, cert_2), (7, 1, cert_7), (13, 1, cert_13), (83, 1, cert_83)]⟩
def cert_15121 : Cert := ⟨15121, 11, [(2, 4, cert_2), (3, 3, cert_3), (5, 1, cert_5), (7, 1, cert_7)]⟩
def cert_15131 : Cert := ⟨15131, 2, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (89, 1, cert_89)]⟩
def cert_15137 : Cert := ⟨15137, 3, [(2, 5, cert_2), (11, 1, cert_11), (43, 1, cert_43)]⟩
def cert_15139 : Cert := ⟨15139, 2, [(2, 1, cert_2), (3, 2, cert_3), (29, 2, cert_29)]⟩
def cert_15149 : Cert := ⟨15149, 2, [(2, 2, cert_2), (7, 1, cert_7), (541, 1, cert_541)]⟩
def cert_15161 : Cert := ⟨15161, 3, [(2, 3, cert_2), (5, 1, cert_5), (379, 1, cert_379)]⟩
def cert_15173 : Cert := ⟨15173, 2, [(2, 2, cert_2), (3793, 1, cert_3793)]⟩
def cert_15187 : Cert := ⟨15187, 2, [(2, 1, cert_2), (3, 1, cert_3), (2531, 1, cert_2531)]⟩
def cert_15193 : Cert := ⟨15193, 5, [(2, 3, cert_2), (3, 2, cert_3), (211, 1, cert_211)]⟩
def cert_15199 : Cert := ⟨15199, 6, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (149, 1, cert_149)]⟩
def cert_15217 : Cert := ⟨15217, 10, [(2, 4, cert_2), (3, 1, cert_3), (317, 1, cert_317)]⟩
def cert_15227 : Cert := ⟨15227, 2, [(2, 1, cert_2), (23, 1, cert_23), (331, 1, cert_331)]⟩
def cert_15233 : Cert := ⟨15233, 3, [(2, 7, cert_2), (7, 1, cert_7), (17, 1, cert_17)]⟩
def cert_15241 : Cert := ⟨15241, 11, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (127, 1, cert_127)]⟩
def cert_15259 : Cert := ⟨15259, 2, [(2, 1, cert_2), (3, 1, cert_3), (2543, 1, cert_2543)]⟩
def cert_15263 : Cert := ⟨15263, 5, [(2, 1, cert_2), (13, 1, cert_13), (587, 1, cert_587)]⟩
def cert_15269 : Cert := ⟨15269, 2, [(2, 2, cert_2), (11, 1, cert_11), (347, 1, cert_347)]⟩
def cert_15271 : Cert := ⟨15271, 11, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (509, 1, cert_509)]⟩
def cert_15277 : Cert := ⟨15277, 6, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (67, 1, cert_67)]⟩
def cert_15287 : Cert := ⟨15287, 5, [(2, 1, cert_2), (7643, 1, cert_7643)]⟩
def cert_15289 : Cert := ⟨15289, 11, [(2, 3, cert_2), (3, 1, cert_3), (7, 2, cert_7), (13, 1, cert_13)]⟩
def cert_15299 : Cert := ⟨15299, 2, [(2, 1, cert_2), (7649, 1, cert_7649)]⟩
def cert_15307 : Cert := ⟨15307, 3, [(2, 1, cert_2), (3, 1, cert_3), (2551, 1, cert_2551)]⟩
def cert_15313 : Cert := ⟨15313, 5, [(2, 4, cert_2), (3, 1, cert_3), (11, 1, cert_11), (29, 1, cert_29)]⟩
def cert_15319 : Cert := ⟨15319, 3, [(2, 1, cert_2), (3, 2, cert_3), (23, 1, cert_23), (37, 1, cert_37)]⟩
def cert_15329 : Cert := ⟨15329, 3, [(2, 5, cert_2), (479, 1, cert_479)]⟩
def cert_15331 : Cert := ⟨15331, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (73, 1, cert_73)]⟩
def cert_15349 : Cert := ⟨15349, 2, [(2, 2, cert_2), (3, 1, cert_3), (1279, 1, cert_1279)]⟩
def cert_15359 : Cert := ⟨15359, 11, [(2, 1, cert_2), (7, 1, cert_7), (1097, 1, cert_1097)]⟩
def cert_15361 : Cert := ⟨15361, 7, [(2, 10, cert_2), (3, 1, cert_3), (5, 1, cert_5)]⟩
def cert_15373 : Cert := ⟨15373, 2, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (61, 1, cert_61)]⟩
def cert_15377 : Cert := ⟨15377, 3, [(2, 4, cert_2), (31, 2, cert_31)]⟩
def cert_15383 : Cert := ⟨15383, 5, [(2, 1, cert_2), (7691, 1, cert_7691)]⟩
def cert_15391 : Cert := ⟨15391, 12, [(2, 1, cert_2), (3, 4, cert_3), (5, 1, cert_5), (19, 1, cert_19)]⟩
def cert_15401 : Cert := ⟨15401, 6, [(2, 3, cert_2), (5, 2, cert_5), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_15413 : Cert := ⟨15413, 2, [(2, 2, cert_2), (3853, 1, cert_3853)]⟩
def cert_15427 : Cert := ⟨15427, 2, [(2, 1, cert_2), (3, 2, cert_3), (857, 1, cert_857)]⟩
def cert_15439 : Cert := ⟨15439, 3, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (83, 1, cert_83)]⟩
def cert_15443 : Cert := ⟨15443, 2, [(2, 1, cert_2), (7, 1, cert_7), (1103, 1, cert_1103)]⟩
def cert_15451 : Cert := ⟨15451, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (103, 1, cert_103)]⟩
def cert_15461 : Cert := ⟨15461, 2, [(2, 2, cert_2), (5, 1, cert_5), (773, 1, cert_773)]⟩
def cert_15467 : Cert := ⟨15467, 5, [(2, 1, cert_2), (11, 1, cert_11), (19, 1, cert_19), (37, 1, cert_37)]⟩
def cert_15473 : Cert := ⟨15473, 3, [(2, 4, cert_2), (967, 1, cert_967)]⟩
def cert_15493 : Cert := ⟨15493, 5, [(2, 2, cert_2), (3, 1, cert_3), (1291, 1, cert_1291)]⟩
def cert_15497 : Cert := ⟨15497, 3, [(2, 3, cert_2), (13, 1, cert_13), (149, 1, cert_149)]⟩
def cert_15511 : Cert := ⟨15511, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (47, 1, cert_47)]⟩
def cert_15527 : Cert := ⟨15527, 5, [(2, 1, cert_2), (7, 1, cert_7), (1109, 1, cert_1109)]⟩
def cert_15541 : Cert := ⟨15541, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (37, 1, cert_37)]⟩
def cert_15551 : Cert := ⟨15551, 7, [(2, 1, cert_2), (5, 2, cert_5), (311, 1, cert_311)]⟩
def cert_15559 : Cert := ⟨15559, 3, [(2, 1, cert_2), (3, 1, cert_3), (2593, 1, cert_2593)]⟩
def cert_15569 : Cert := ⟨15569, 3, [(2, 4, cert_2), (7, 1, cert_7), (139, 1, cert_139)]⟩
def cert_15581 : Cert := ⟨15581, 2, [(2, 2, cert_2), (5, 1, cert_5), (19, 1, cert_19), (41, 1, cert_41)]⟩
def cert_15583 : Cert := ⟨15583, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (53, 1, cert_53)]⟩
def cert_15601 : Cert := ⟨15601, 23, [(2, 4, cert_2), (3, 1, cert_3), (5, 2, cert_5), (13, 1, cert_13)]⟩
def cert_15607 : Cert := ⟨15607, 3, [(2, 1, cert_2), (3, 3, cert_3), (17, 2, cert_17)]⟩
def cert_15619 : Cert := ⟨15619, 7, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (137, 1, cert_137)]⟩
def cert_15629 : Cert := ⟨15629, 2, [(2, 2, cert_2), (3907, 1, cert_3907)]⟩
def cert_15641 : Cert := ⟨15641, 3, [(2, 3, cert_2), (5, 1, cert_5), (17, 1, cert_17), (23, 1, cert_23)]⟩
def cert_15643 : Cert := ⟨15643, 5, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (79, 1, cert_79)]⟩
def cert_15647 : Cert := ⟨15647, 5, [(2, 1, cert_2), (7823, 1, cert_7823)]⟩
def cert_15649 : Cert := ⟨15649, 11, [(2, 5, cert_2), (3, 1, cert_3), (163, 1, cert_163)]⟩
def cert_15661 : Cert := ⟨15661, 2, [(2, 2, cert_2), (3, 3, cert_3), (5, 1, cert_5), (29, 1, cert_29)]⟩
def cert_15667 : Cert := ⟨15667, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (373, 1, cert_373)]⟩
def cert_15671 : Cert := ⟨15671, 13, [(2, 1, cert_2), (5, 1, cert_5), (1567, 1, cert_1567)]⟩
def cert_15679 : Cert := ⟨15679, 11, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (67, 1, cert_67)]⟩
def cert_15683 : Cert := ⟨15683, 2, [(2, 1, cert_2), (7841, 1, cert_7841)]⟩
def cert_15727 : Cert := ⟨15727, 3, [(2, 1, cert_2), (3, 1, cert_3), (2621, 1, cert_2621)]⟩
def cert_15731 : Cert := ⟨15731, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 2, cert_11), (13, 1, cert_13)]⟩
def cert_15733 : Cert := ⟨15733, 6, [(2, 2, cert_2), (3, 2, cert_3), (19, 1, cert_19), (23, 1, cert_23)]⟩
def cert_15737 : Cert := ⟨15737, 3, [(2, 3, cert_2), (7, 1, cert_7), (281, 1, cert_281)]⟩
def cert_15739 : Cert := ⟨15739, 2, [(2, 1, cert_2), (3, 1, cert_3), (43, 1, cert_43), (61, 1, cert_61)]⟩
def cert_15749 : Cert := ⟨15749, 2, [(2, 2, cert_2), (31, 1, cert_31), (127, 1, cert_127)]⟩
def cert_15761 : Cert := ⟨15761, 3, [(2, 4, cert_2), (5, 1, cert_5), (197, 1, cert_197)]⟩
def cert_15767 : Cert := ⟨15767, 5, [(2, 1, cert_2), (7883, 1, cert_7883)]⟩
def cert_15773 : Cert := ⟨15773, 2, [(2, 2, cert_2), (3943, 1, cert_3943)]⟩
def cert_15787 : Cert := ⟨15787, 2, [(2, 1, cert_2), (3, 2, cert_3), (877, 1, cert_877)]⟩
def cert_15791 : Cert := ⟨15791, 29, [(2, 1, cert_2), (5, 1, cert_5), (1579, 1, cert_1579)]⟩
def cert_15797 : Cert := ⟨15797, 2, [(2, 2, cert_2), (11, 1, cert_11), (359, 1, cert_359)]⟩
def cert_15803 : Cert := ⟨15803, 2, [(2, 1, cert_2), (7901, 1, cert_7901)]⟩
def cert_15809 : Cert := ⟨15809, 3, [(2, 6, cert_2), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_15817 : Cert := ⟨15817, 5, [(2, 3, cert_2), (3, 1, cert_3), (659, 1, cert_659)]⟩
def cert_15823 : Cert := ⟨15823, 3, [(2, 1, cert_2), (3, 3, cert_3), (293, 1, cert_293)]⟩
def cert_15859 : Cert := ⟨15859, 2, [(2, 1, cert_2), (3, 2, cert_3), (881, 1, cert_881)]⟩
def cert_15877 : Cert := ⟨15877, 5, [(2, 2, cert_2), (3, 4, cert_3), (7, 2, cert_7)]⟩
def cert_15881 : Cert := ⟨15881, 3, [(2, 3, cert_2), (5, 1, cert_5), (397, 1, cert_397)]⟩
def cert_15887 : Cert := ⟨15887, 5, [(2, 1, cert_2), (13, 2, cert_13), (47, 1, cert_47)]⟩
def cert_15889 : Cert := ⟨15889, 21, [(2, 4, cert_2), (3, 1, cert_3), (331, 1, cert_331)]⟩
def cert_15901 : Cert := ⟨15901, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (53, 1, cert_53)]⟩
def cert_15907 : Cert := ⟨15907, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (241, 1, cert_241)]⟩
def cert_15913 : Cert := ⟨15913, 5, [(2, 3, cert_2), (3, 2, cert_3), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_15919 : Cert := ⟨15919, 6, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (379, 1, cert_379)]⟩
def cert_15923 : Cert := ⟨15923, 2, [(2, 1, cert_2), (19, 1, cert_19), (419, 1, cert_419)]⟩
def cert_15937 : Cert := ⟨15937, 7, [(2, 6, cert_2), (3, 1, cert_3), (83, 1, cert_83)]⟩
def cert_15959 : Cert := ⟨15959, 11, [(2, 1, cert_2), (79, 1, cert_79), (101, 1, cert_101)]⟩
def cert_15971 : Cert := ⟨15971, 2, [(2, 1, cert_2), (5, 1, cert_5), (1597, 1, cert_1597)]⟩
def cert_15973 : Cert := ⟨15973, 7, [(2, 2, cert_2), (3, 1, cert_3), (11, 3, cert_11)]⟩
def cert_15991 : Cert := ⟨15991, 12, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (41, 1, cert_41)]⟩
def cert_16001 : Cert := ⟨16001, 3, [(2, 7, cert_2), (5, 3, cert_5)]⟩
def cert_16007 : Cert := ⟨16007, 5, [(2, 1, cert_2), (53, 1, cert_53), (151, 1, cert_151)]⟩
def cert_16033 : Cert := ⟨16033, 5, [(2, 5, cert_2), (3, 1, cert_3), (167, 1, cert_167)]⟩
def cert_16057 : Cert := ⟨16057, 7, [(2, 3, cert_2), (3, 2, cert_3), (223, 1, cert_223)]⟩
def cert_16061 : Cert := ⟨16061, 12, [(2, 2, cert_2), (5, 1, cert_5), (11, 1, cert_11), (73, 1, cert_73)]⟩
def cert_16063 : Cert := ⟨16063, 5, [(2, 1, cert_2), (3, 1, cert_3), (2677, 1, cert_2677)]⟩
def cert_16067 : Cert := ⟨16067, 2, [(2, 1, cert_2), (29, 1, cert_29), (277, 1, cert_277)]⟩
def cert_16069 : Cert := ⟨16069, 2, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (103, 1, cert_103)]⟩
def cert_16073 : Cert := ⟨16073, 3, [(2, 3, cert_2), (7, 2, cert_7), (41, 1, cert_41)]⟩
def cert_16087 : Cert := ⟨16087, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (383, 1, cert_383)]⟩
def cert_16091 : Cert := ⟨16091, 6, [(2, 1, cert_2), (5, 1, cert_5), (1609, 1, cert_1609)]⟩
def cert_16097 : Cert := ⟨16097, 3, [(2, 5, cert_2), (503, 1, cert_503)]⟩
def cert_16103 : Cert := ⟨16103, 5, [(2, 1, cert_2), (83, 1, cert_83), (97, 1, cert_97)]⟩
def cert_16111 : Cert := ⟨16111, 7, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (179, 1, cert_179)]⟩
def cert_16127 : Cert := ⟨16127, 5, [(2, 1, cert_2), (11, 1, cert_11), (733, 1, cert_733)]⟩
def cert_16139 : Cert := ⟨16139, 2, [(2, 1, cert_2), (8069, 1, cert_8069)]⟩
def cert_16141 : Cert := ⟨16141, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (269, 1, cert_269)]⟩
def cert_16183 : Cert := ⟨16183, 3, [(2, 1, cert_2), (3, 2, cert_3), (29, 1, cert_29), (31, 1, cert_31)]⟩
def cert_16187 : Cert := ⟨16187, 2, [(2, 1, cert_2), (8093, 1, cert_8093)]⟩
def cert_16189 : Cert := ⟨16189, 2, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (71, 1, cert_71)]⟩
def cert_16193 : Cert := ⟨16193, 5, [(2, 6, cert_2), (11, 1, cert_11), (23, 1, cert_23)]⟩
def cert_16217 : Cert := ⟨16217, 3, [(2, 3, cert_2), (2027, 1, cert_2027)]⟩
def cert_16223 : Cert := ⟨16223, 5, [(2, 1, cert_2), (8111, 1, cert_8111)]⟩
def cert_16229 : Cert := ⟨16229, 2, [(2, 2, cert_2), (4057, 1, cert_4057)]⟩
def cert_16231 : Cert := ⟨16231, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (541, 1, cert_541)]⟩
def cert_16249 : Cert := ⟨16249, 17, [(2, 3, cert_2), (3, 1, cert_3), (677, 1, cert_677)]⟩
def cert_16253 : Cert := ⟨16253, 2, [(2, 2, cert_2), (17, 1, cert_17), (239, 1, cert_239)]⟩
def cert_16267 : Cert := ⟨16267, 3, [(2, 1, cert_2), (3, 1, cert_3), (2711, 1, cert_2711)]⟩
def cert_16273 : Cert := ⟨16273, 7, [(2, 4, cert_2), (3, 2, cert_3), (113, 1, cert_113)]⟩
def cert_16301 : Cert := ⟨16301, 2, [(2, 2, cert_2), (5, 2, cert_5), (163, 1, cert_163)]⟩
def cert_16319 : Cert := ⟨16319, 7, [(2, 1, cert_2), (41, 1, cert_41), (199, 1, cert_199)]⟩
def cert_16333 : Cert := ⟨16333, 2, [(2, 2, cert_2), (3, 1, cert_3), (1361, 1, cert_1361)]⟩
def cert_16339 : Cert := ⟨16339, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (389, 1, cert_389)]⟩
def cert_16349 : Cert := ⟨16349, 2, [(2, 2, cert_2), (61, 1, cert_61), (67, 1, cert_67)]⟩
def cert_16361 : Cert := ⟨16361, 3, [(2, 3, cert_2), (5, 1, cert_5), (409, 1, cert_409)]⟩
def cert_16363 : Cert := ⟨16363, 2, [(2, 1, cert_2), (3, 4, cert_3), (101, 1, cert_101)]⟩
def cert_16369 : Cert := ⟨16369, 7, [(2, 4, cert_2), (3, 1, cert_3), (11, 1, cert_11), (31, 1, cert_31)]⟩
def cert_16381 : Cert := ⟨16381, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_16411 : Cert := ⟨16411, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (547, 1, cert_547)]⟩
def cert_16417 : Cert := ⟨16417, 10, [(2, 5, cert_2), (3, 3, cert_3), (19, 1, cert_19)]⟩
def cert_16421 : Cert := ⟨16421, 2, [(2, 2, cert_2), (5, 1, cert_5), (821, 1, cert_821)]⟩
def cert_16427 : Cert := ⟨16427, 2, [(2, 1, cert_2), (43, 1, cert_43), (191, 1, cert_191)]⟩
def cert_16433 : Cert := ⟨16433, 3, [(2, 4, cert_2), (13, 1, cert_13), (79, 1, cert_79)]⟩
def cert_16447 : Cert := ⟨16447, 3, [(2, 1, cert_2), (3, 1, cert_3), (2741, 1, cert_2741)]⟩
def cert_16451 : Cert := ⟨16451, 7, [(2, 1, cert_2), (5, 2, cert_5), (7, 1, cert_7), (47, 1, cert_47)]⟩
def cert_16453 : Cert := ⟨16453, 2, [(2, 2, cert_2), (3, 2, cert_3), (457, 1, cert_457)]⟩
def cert_16477 : Cert := ⟨16477, 2, [(2, 2, cert_2), (3, 1, cert_3), (1373, 1, cert_1373)]⟩
def cert_16481 : Cert := ⟨16481, 6, [(2, 5, cert_2), (5, 1, cert_5), (103, 1, cert_103)]⟩
def cert_16487 : Cert := ⟨16487, 5, [(2, 1, cert_2), (8243, 1, cert_8243)]⟩
def cert_16493 : Cert := ⟨16493, 2, [(2, 2, cert_2), (7, 1, cert_7), (19, 1, cert_19), (31, 1, cert_31)]⟩
def cert_16519 : Cert := ⟨16519, 3, [(2, 1, cert_2), (3, 1, cert_3), (2753, 1, cert_2753)]⟩
def cert_16529 : Cert := ⟨16529, 3, [(2, 4, cert_2), (1033, 1, cert_1033)]⟩
def cert_16547 : Cert := ⟨16547, 2, [(2, 1, cert_2), (8273, 1, cert_8273)]⟩
def cert_16553 : Cert := ⟨16553, 3, [(2, 3, cert_2), (2069, 1, cert_2069)]⟩
def cert_16561 : Cert := ⟨16561, 7, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (23, 1, cert_23)]⟩
def cert_16567 : Cert := ⟨16567, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (251, 1, cert_251)]⟩
def cert_16573 : Cert := ⟨16573, 2, [(2, 2, cert_2), (3, 1, cert_3), (1381, 1, cert_1381)]⟩
def cert_16603 : Cert := ⟨16603, 2, [(2, 1, cert_2), (3, 1, cert_3), (2767, 1, cert_2767)]⟩
def cert_16607 : Cert := ⟨16607, 5, [(2, 1, cert_2), (19, 2, cert_19), (23, 1, cert_23)]⟩
def cert_16619 : Cert := ⟨16619, 2, [(2, 1, cert_2), (7, 1, cert_7), (1187, 1, cert_1187)]⟩
def cert_16631 : Cert := ⟨16631, 19, [(2, 1, cert_2), (5, 1, cert_5), (1663, 1, cert_1663)]⟩
def cert_16633 : Cert := ⟨16633, 15, [(2, 3, cert_2), (3, 3, cert_3), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_16649 : Cert := ⟨16649, 3, [(2, 3, cert_2), (2081, 1, cert_2081)]⟩
def cert_16651 : Cert := ⟨16651, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 2, cert_5), (37, 1, cert_37)]⟩
def cert_16657 : Cert := ⟨16657, 5, [(2, 4, cert_2), (3, 1, cert_3), (347, 1, cert_347)]⟩
def cert_16661 : Cert := ⟨16661, 10, [(2, 2, cert_2), (5, 1, cert_5), (7, 2, cert_7), (17, 1, cert_17)]⟩
def cert_16673 : Cert := ⟨16673, 3, [(2, 5, cert_2), (521, 1, cert_521)]⟩
def cert_16691 : Cert := ⟨16691, 6, [(2, 1, cert_2), (5, 1, cert_5), (1669, 1, cert_1669)]⟩
def cert_16693 : Cert := ⟨16693, 2, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (107, 1, cert_107)]⟩
def cert_16699 : Cert := ⟨16699, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 2, cert_11), (23, 1, cert_23)]⟩
def cert_16703 : Cert := ⟨16703, 5, [(2, 1, cert_2), (7, 1, cert_7), (1193, 1, cert_1193)]⟩
def cert_16729 : Cert := ⟨16729, 13, [(2, 3, cert_2), (3, 1, cert_3), (17, 1, cert_17), (41, 1, cert_41)]⟩
def cert_16741 : Cert := ⟨16741, 6, [(2, 2, cert_2), (3, 3, cert_3), (5, 1, cert_5), (31, 1, cert_31)]⟩
def cert_16747 : Cert := ⟨16747, 2, [(2, 1, cert_2), (3, 1, cert_3), (2791, 1, cert_2791)]⟩
def cert_16759 : Cert := ⟨16759, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 2, cert_7), (19, 1, cert_19)]⟩
def cert_16763 : Cert := ⟨16763, 2, [(2, 1, cert_2), (17, 2, cert_17), (29, 1, cert_29)]⟩
def cert_16787 : Cert := ⟨16787, 2, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (109, 1, cert_109)]⟩
def cert_16811 : Cert := ⟨16811, 7, [(2, 1, cert_2), (5, 1, cert_5), (41, 2, cert_41)]⟩
def cert_16823 : Cert := ⟨16823, 5, [(2, 1, cert_2), (13, 1, cert_13), (647, 1, cert_647)]⟩
def cert_16829 : Cert := ⟨16829, 2, [(2, 2, cert_2), (7, 1, cert_7), (601, 1, cert_601)]⟩
def cert_16831 : Cert := ⟨16831, 6, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_16843 : Cert := ⟨16843, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (401, 1, cert_401)]⟩
def cert_16871 : Cert := ⟨16871, 17, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (241, 1, cert_241)]⟩
def cert_16879 : Cert := ⟨16879, 3, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (97, 1, cert_97)]⟩
def cert_16883 : Cert := ⟨16883, 2, [(2, 1, cert_2), (23, 1, cert_23), (367, 1, cert_367)]⟩
def cert_16889 : Cert := ⟨16889, 3, [(2, 3, cert_2), (2111, 1, cert_2111)]⟩
def cert_16901 : Cert := ⟨16901, 2, [(2, 2, cert_2), (5, 2, cert_5), (13, 2, cert_13)]⟩
def cert_16903 : Cert := ⟨16903, 3, [(2, 1, cert_2), (3, 3, cert_3), (313, 1, cert_313)]⟩
def cert_16921 : Cert := ⟨16921, 17, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (47, 1, cert_47)]⟩
def cert_16927 : Cert := ⟨16927, 6, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (31, 1, cert_31)]⟩
def cert_16931 : Cert := ⟨16931, 2, [(2, 1, cert_2), (5, 1, cert_5), (1693, 1, cert_1693)]⟩
def cert_16937 : Cert := ⟨16937, 3, [(2, 3, cert_2), (29, 1, cert_29), (73, 1, cert_73)]⟩
def cert_16943 : Cert := ⟨16943, 5, [(2, 1, cert_2), (43, 1, cert_43), (197, 1, cert_197)]⟩
def cert_16963 : Cert := ⟨16963, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (257, 1, cert_257)]⟩
def cert_16979 : Cert := ⟨16979, 2, [(2, 1, cert_2), (13, 1, cert_13), (653, 1, cert_653)]⟩
def cert_16981 : Cert := ⟨16981, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (283, 1, cert_283)]⟩
def cert_16987 : Cert := ⟨16987, 3, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (149, 1, cert_149)]⟩
def cert_16993 : Cert := ⟨16993, 10, [(2, 5, cert_2), (3, 2, cert_3), (59, 1, cert_59)]⟩
def cert_17011 : Cert := ⟨17011, 2, [(2, 1, cert_2), (3, 5, cert_3), (5, 1, cert_5), (7, 1, cert_7)]⟩
def cert_17021 : Cert := ⟨17021, 2, [(2, 2, cert_2), (5, 1, cert_5), (23, 1, cert_23), (37, 1, cert_37)]⟩
def cert_17027 : Cert := ⟨17027, 2, [(2, 1, cert_2), (8513, 1, cert_8513)]⟩
def cert_17029 : Cert := ⟨17029, 10, [(2, 2, cert_2), (3, 2, cert_3), (11, 1, cert_11), (43, 1, cert_43)]⟩
def cert_17033 : Cert := ⟨17033, 3, [(2, 3, cert_2), (2129, 1, cert_2129)]⟩
def cert_17041 : Cert := ⟨17041, 7, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (71, 1, cert_71)]⟩
def cert_17047 : Cert := ⟨17047, 3, [(2, 1, cert_2), (3, 2, cert_3), (947, 1, cert_947)]⟩
def cert_17053 : Cert := ⟨17053, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 2, cert_7), (29, 1, cert_29)]⟩
def cert_17077 : Cert := ⟨17077, 2, [(2, 2, cert_2), (3, 1, cert_3), (1423, 1, cert_1423)]⟩
def cert_17093 : Cert := ⟨17093, 2, [(2, 2, cert_2), (4273, 1, cert_4273)]⟩
def cert_17099 : Cert := ⟨17099, 2, [(2, 1, cert_2), (83, 1, cert_83), (103, 1, cert_103)]⟩
def cert_17107 : Cert := ⟨17107, 3, [(2, 1, cert_2), (3, 1, cert_3), (2851, 1, cert_2851)]⟩
def cert_17117 : Cert := ⟨17117, 3, [(2, 2, cert_2), (11, 1, cert_11), (389, 1, cert_389)]⟩
def cert_17123 : Cert := ⟨17123, 2, [(2, 1, cert_2), (7, 1, cert_7), (1223, 1, cert_1223)]⟩
def cert_17137 : Cert := ⟨17137, 5, [(2, 4, cert_2), (3, 2, cert_3), (7, 1, cert_7), (17, 1, cert_17)]⟩
def cert_17159 : Cert := ⟨17159, 7, [(2, 1, cert_2), (23, 1, cert_23), (373, 1, cert_373)]⟩
def cert_17167 : Cert := ⟨17167, 3, [(2, 1, cert_2), (3, 1, cert_3), (2861, 1, cert_2861)]⟩
def cert_17183 : Cert := ⟨17183, 5, [(2, 1, cert_2), (11, 2, cert_11), (71, 1, cert_71)]⟩
def cert_17189 : Cert := ⟨17189, 2, [(2, 2, cert_2), (4297, 1, cert_4297)]⟩
def cert_17191 : Cert := ⟨17191, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (191, 1, cert_191)]⟩
def cert_17203 : Cert := ⟨17203, 2, [(2, 1, cert_2), (3, 1, cert_3), (47, 1, cert_47), (61, 1, cert_61)]⟩
def cert_17207 : Cert := ⟨17207, 5, [(2, 1, cert_2), (7, 1, cert_7), (1229, 1, cert_1229)]⟩
def cert_17209 : Cert := ⟨17209, 14, [(2, 3, cert_2), (3, 2, cert_3), (239, 1, cert_239)]⟩
def cert_17231 : Cert := ⟨17231, 13, [(2, 1, cert_2), (5, 1, cert_5), (1723, 1, cert_1723)]⟩
def cert_17239 : Cert := ⟨17239, 6, [(2, 1, cert_2), (3, 1, cert_3), (13, 2, cert_13), (17, 1, cert_17)]⟩
def cert_17257 : Cert := ⟨17257, 5, [(2, 3, cert_2), (3, 1, cert_3), (719, 1, cert_719)]⟩
def cert_17291 : Cert := ⟨17291, 6, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_17293 : Cert := ⟨17293, 7, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (131, 1, cert_131)]⟩
def cert_17299 : Cert := ⟨17299, 2, [(2, 1, cert_2), (3, 2, cert_3), (31, 2, cert_31)]⟩
def cert_17317 : Cert := ⟨17317, 2, [(2, 2, cert_2), (3, 2, cert_3), (13, 1, cert_13), (37, 1, cert_37)]⟩
def cert_17321 : Cert := ⟨17321, 3, [(2, 3, cert_2), (5, 1, cert_5), (433, 1, cert_433)]⟩
def cert_17327 : Cert := ⟨17327, 5, [(2, 1, cert_2), (8663, 1, cert_8663)]⟩
def cert_17333 : Cert := ⟨17333, 2, [(2, 2, cert_2), (7, 1, cert_7), (619, 1, cert_619)]⟩
def cert_17341 : Cert := ⟨17341, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 2, cert_17)]⟩
def cert_17351 : Cert := ⟨17351, 11, [(2, 1, cert_2), (5, 2, cert_5), (347, 1, cert_347)]⟩
def cert_17359 : Cert := ⟨17359, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (263, 1, cert_263)]⟩
def cert_17377 : Cert := ⟨17377, 7, [(2, 5, cert_2), (3, 1, cert_3), (181, 1, cert_181)]⟩
def cert_17383 : Cert := ⟨17383, 5, [(2, 1, cert_2), (3, 1, cert_3), (2897, 1, cert_2897)]⟩
def cert_17387 : Cert := ⟨17387, 2, [(2, 1, cert_2), (8693, 1, cert_8693)]⟩
def cert_17389 : Cert := ⟨17389, 2, [(2, 2, cert_2), (3, 3, cert_3), (7, 1, cert_7), (23, 1, cert_23)]⟩
theorem prime_7927 : Nat.Prime 7927 := prime_of_valid (c := cert_7927) (by decide)
theorem prime_7933 : Nat.Prime 7933 := prime_of_valid (c := cert_7933) (by decide)
theorem prime_7937 : Nat.Prime 7937 := prime_of_valid (c := cert_7937) (by decide)
theorem prime_7949 : Nat.Prime 7949 := prime_of_valid (c := cert_7949) (by decide)
theorem prime_7951 : Nat.Prime 7951 := prime_of_valid (c := cert_7951) (by decide)
theorem prime_7963 : Nat.Prime 7963 := prime_of_valid (c := cert_7963) (by decide)
theorem prime_7993 : Nat.Prime 7993 := prime_of_valid (c := cert_7993) (by decide)
theorem prime_8009 : Nat.Prime 8009 := prime_of_valid (c := cert_8009) (by decide)
theorem prime_8011 : Nat.Prime 8011 := prime_of_valid (c := cert_8011) (by decide)
theorem prime_8017 : Nat.Prime 8017 := prime_of_valid (c := cert_8017) (by decide)
theorem prime_8039 : Nat.Prime 8039 := prime_of_valid (c := cert_8039) (by decide)
theorem prime_8053 : Nat.Prime 8053 := prime_of_valid (c := cert_8053) (by decide)
theorem prime_8059 : Nat.Prime 8059 := prime_of_valid (c := cert_8059) (by decide)
theorem prime_8069 : Nat.Prime 8069 := prime_of_valid (c := cert_8069) (by decide)
theorem prime_8081 : Nat.Prime 8081 := prime_of_valid (c := cert_8081) (by decide)
theorem prime_8087 : Nat.Prime 8087 := prime_of_valid (c := cert_8087) (by decide)
theorem prime_8089 : Nat.Prime 8089 := prime_of_valid (c := cert_8089) (by decide)
theorem prime_8093 : Nat.Prime 8093 := prime_of_valid (c := cert_8093) (by decide)
theorem prime_8101 : Nat.Prime 8101 := prime_of_valid (c := cert_8101) (by decide)
theorem prime_8111 : Nat.Prime 8111 := prime_of_valid (c := cert_8111) (by decide)
theorem prime_8117 : Nat.Prime 8117 := prime_of_valid (c := cert_8117) (by decide)
theorem prime_8123 : Nat.Prime 8123 := prime_of_valid (c := cert_8123) (by decide)
theorem prime_8147 : Nat.Prime 8147 := prime_of_valid (c := cert_8147) (by decide)
theorem prime_8161 : Nat.Prime 8161 := prime_of_valid (c := cert_8161) (by decide)
theorem prime_8167 : Nat.Prime 8167 := prime_of_valid (c := cert_8167) (by decide)
theorem prime_8171 : Nat.Prime 8171 := prime_of_valid (c := cert_8171) (by decide)
theorem prime_8179 : Nat.Prime 8179 := prime_of_valid (c := cert_8179) (by decide)
theorem prime_8191 : Nat.Prime 8191 := prime_of_valid (c := cert_8191) (by decide)
theorem prime_8209 : Nat.Prime 8209 := prime_of_valid (c := cert_8209) (by decide)
theorem prime_8219 : Nat.Prime 8219 := prime_of_valid (c := cert_8219) (by decide)
theorem prime_8221 : Nat.Prime 8221 := prime_of_valid (c := cert_8221) (by decide)
theorem prime_8231 : Nat.Prime 8231 := prime_of_valid (c := cert_8231) (by decide)
theorem prime_8233 : Nat.Prime 8233 := prime_of_valid (c := cert_8233) (by decide)
theorem prime_8237 : Nat.Prime 8237 := prime_of_valid (c := cert_8237) (by decide)
theorem prime_8243 : Nat.Prime 8243 := prime_of_valid (c := cert_8243) (by decide)
theorem prime_8263 : Nat.Prime 8263 := prime_of_valid (c := cert_8263) (by decide)
theorem prime_8269 : Nat.Prime 8269 := prime_of_valid (c := cert_8269) (by decide)
theorem prime_8273 : Nat.Prime 8273 := prime_of_valid (c := cert_8273) (by decide)
theorem prime_8287 : Nat.Prime 8287 := prime_of_valid (c := cert_8287) (by decide)
theorem prime_8291 : Nat.Prime 8291 := prime_of_valid (c := cert_8291) (by decide)
theorem prime_8293 : Nat.Prime 8293 := prime_of_valid (c := cert_8293) (by decide)
theorem prime_8297 : Nat.Prime 8297 := prime_of_valid (c := cert_8297) (by decide)
theorem prime_8311 : Nat.Prime 8311 := prime_of_valid (c := cert_8311) (by decide)
theorem prime_8317 : Nat.Prime 8317 := prime_of_valid (c := cert_8317) (by decide)
theorem prime_8329 : Nat.Prime 8329 := prime_of_valid (c := cert_8329) (by decide)
theorem prime_8353 : Nat.Prime 8353 := prime_of_valid (c := cert_8353) (by decide)
theorem prime_8363 : Nat.Prime 8363 := prime_of_valid (c := cert_8363) (by decide)
theorem prime_8369 : Nat.Prime 8369 := prime_of_valid (c := cert_8369) (by decide)
theorem prime_8377 : Nat.Prime 8377 := prime_of_valid (c := cert_8377) (by decide)
theorem prime_8387 : Nat.Prime 8387 := prime_of_valid (c := cert_8387) (by decide)
theorem prime_8389 : Nat.Prime 8389 := prime_of_valid (c := cert_8389) (by decide)
theorem prime_8419 : Nat.Prime 8419 := prime_of_valid (c := cert_8419) (by decide)
theorem prime_8423 : Nat.Prime 8423 := prime_of_valid (c := cert_8423) (by decide)
theorem prime_8429 : Nat.Prime 8429 := prime_of_valid (c := cert_8429) (by decide)
theorem prime_8431 : Nat.Prime 8431 := prime_of_valid (c := cert_8431) (by decide)
theorem prime_8443 : Nat.Prime 8443 := prime_of_valid (c := cert_8443) (by decide)
theorem prime_8447 : Nat.Prime 8447 := prime_of_valid (c := cert_8447) (by decide)
theorem prime_8461 : Nat.Prime 8461 := prime_of_valid (c := cert_8461) (by decide)
theorem prime_8467 : Nat.Prime 8467 := prime_of_valid (c := cert_8467) (by decide)
theorem prime_8501 : Nat.Prime 8501 := prime_of_valid (c := cert_8501) (by decide)
theorem prime_8513 : Nat.Prime 8513 := prime_of_valid (c := cert_8513) (by decide)
theorem prime_8521 : Nat.Prime 8521 := prime_of_valid (c := cert_8521) (by decide)
theorem prime_8527 : Nat.Prime 8527 := prime_of_valid (c := cert_8527) (by decide)
theorem prime_8537 : Nat.Prime 8537 := prime_of_valid (c := cert_8537) (by decide)
theorem prime_8539 : Nat.Prime 8539 := prime_of_valid (c := cert_8539) (by decide)
theorem prime_8543 : Nat.Prime 8543 := prime_of_valid (c := cert_8543) (by decide)
theorem prime_8563 : Nat.Prime 8563 := prime_of_valid (c := cert_8563) (by decide)
theorem prime_8573 : Nat.Prime 8573 := prime_of_valid (c := cert_8573) (by decide)
theorem prime_8581 : Nat.Prime 8581 := prime_of_valid (c := cert_8581) (by decide)
theorem prime_8597 : Nat.Prime 8597 := prime_of_valid (c := cert_8597) (by decide)
theorem prime_8599 : Nat.Prime 8599 := prime_of_valid (c := cert_8599) (by decide)
theorem prime_8609 : Nat.Prime 8609 := prime_of_valid (c := cert_8609) (by decide)
theorem prime_8623 : Nat.Prime 8623 := prime_of_valid (c := cert_8623) (by decide)
theorem prime_8627 : Nat.Prime 8627 := prime_of_valid (c := cert_8627) (by decide)
theorem prime_8629 : Nat.Prime 8629 := prime_of_valid (c := cert_8629) (by decide)
theorem prime_8641 : Nat.Prime 8641 := prime_of_valid (c := cert_8641) (by decide)
theorem prime_8647 : Nat.Prime 8647 := prime_of_valid (c := cert_8647) (by decide)
theorem prime_8663 : Nat.Prime 8663 := prime_of_valid (c := cert_8663) (by decide)
theorem prime_8669 : Nat.Prime 8669 := prime_of_valid (c := cert_8669) (by decide)
theorem prime_8677 : Nat.Prime 8677 := prime_of_valid (c := cert_8677) (by decide)
theorem prime_8681 : Nat.Prime 8681 := prime_of_valid (c := cert_8681) (by decide)
theorem prime_8689 : Nat.Prime 8689 := prime_of_valid (c := cert_8689) (by decide)
theorem prime_8693 : Nat.Prime 8693 := prime_of_valid (c := cert_8693) (by decide)
theorem prime_8699 : Nat.Prime 8699 := prime_of_valid (c := cert_8699) (by decide)
theorem prime_8707 : Nat.Prime 8707 := prime_of_valid (c := cert_8707) (by decide)
theorem prime_8713 : Nat.Prime 8713 := prime_of_valid (c := cert_8713) (by decide)
theorem prime_8719 : Nat.Prime 8719 := prime_of_valid (c := cert_8719) (by decide)
theorem prime_8731 : Nat.Prime 8731 := prime_of_valid (c := cert_8731) (by decide)
theorem prime_8737 : Nat.Prime 8737 := prime_of_valid (c := cert_8737) (by decide)
theorem prime_8741 : Nat.Prime 8741 := prime_of_valid (c := cert_8741) (by decide)
theorem prime_8747 : Nat.Prime 8747 := prime_of_valid (c := cert_8747) (by decide)
theorem prime_8753 : Nat.Prime 8753 := prime_of_valid (c := cert_8753) (by decide)
theorem prime_8761 : Nat.Prime 8761 := prime_of_valid (c := cert_8761) (by decide)
theorem prime_8779 : Nat.Prime 8779 := prime_of_valid (c := cert_8779) (by decide)
theorem prime_8783 : Nat.Prime 8783 := prime_of_valid (c := cert_8783) (by decide)
theorem prime_8803 : Nat.Prime 8803 := prime_of_valid (c := cert_8803) (by decide)
theorem prime_8807 : Nat.Prime 8807 := prime_of_valid (c := cert_8807) (by decide)
theorem prime_8819 : Nat.Prime 8819 := prime_of_valid (c := cert_8819) (by decide)
theorem prime_8821 : Nat.Prime 8821 := prime_of_valid (c := cert_8821) (by decide)
theorem prime_8831 : Nat.Prime 8831 := prime_of_valid (c := cert_8831) (by decide)
theorem prime_8837 : Nat.Prime 8837 := prime_of_valid (c := cert_8837) (by decide)
theorem prime_8839 : Nat.Prime 8839 := prime_of_valid (c := cert_8839) (by decide)
theorem prime_8849 : Nat.Prime 8849 := prime_of_valid (c := cert_8849) (by decide)
theorem prime_8861 : Nat.Prime 8861 := prime_of_valid (c := cert_8861) (by decide)
theorem prime_8863 : Nat.Prime 8863 := prime_of_valid (c := cert_8863) (by decide)
theorem prime_8867 : Nat.Prime 8867 := prime_of_valid (c := cert_8867) (by decide)
theorem prime_8887 : Nat.Prime 8887 := prime_of_valid (c := cert_8887) (by decide)
theorem prime_8893 : Nat.Prime 8893 := prime_of_valid (c := cert_8893) (by decide)
theorem prime_8923 : Nat.Prime 8923 := prime_of_valid (c := cert_8923) (by decide)
theorem prime_8929 : Nat.Prime 8929 := prime_of_valid (c := cert_8929) (by decide)
theorem prime_8933 : Nat.Prime 8933 := prime_of_valid (c := cert_8933) (by decide)
theorem prime_8941 : Nat.Prime 8941 := prime_of_valid (c := cert_8941) (by decide)
theorem prime_8951 : Nat.Prime 8951 := prime_of_valid (c := cert_8951) (by decide)
theorem prime_8963 : Nat.Prime 8963 := prime_of_valid (c := cert_8963) (by decide)
theorem prime_8969 : Nat.Prime 8969 := prime_of_valid (c := cert_8969) (by decide)
theorem prime_8971 : Nat.Prime 8971 := prime_of_valid (c := cert_8971) (by decide)
theorem prime_8999 : Nat.Prime 8999 := prime_of_valid (c := cert_8999) (by decide)
theorem prime_9001 : Nat.Prime 9001 := prime_of_valid (c := cert_9001) (by decide)
theorem prime_9007 : Nat.Prime 9007 := prime_of_valid (c := cert_9007) (by decide)
theorem prime_9011 : Nat.Prime 9011 := prime_of_valid (c := cert_9011) (by decide)
theorem prime_9013 : Nat.Prime 9013 := prime_of_valid (c := cert_9013) (by decide)
theorem prime_9029 : Nat.Prime 9029 := prime_of_valid (c := cert_9029) (by decide)
theorem prime_9041 : Nat.Prime 9041 := prime_of_valid (c := cert_9041) (by decide)
theorem prime_9043 : Nat.Prime 9043 := prime_of_valid (c := cert_9043) (by decide)
theorem prime_9049 : Nat.Prime 9049 := prime_of_valid (c := cert_9049) (by decide)
theorem prime_9059 : Nat.Prime 9059 := prime_of_valid (c := cert_9059) (by decide)
theorem prime_9067 : Nat.Prime 9067 := prime_of_valid (c := cert_9067) (by decide)
theorem prime_9091 : Nat.Prime 9091 := prime_of_valid (c := cert_9091) (by decide)
theorem prime_9103 : Nat.Prime 9103 := prime_of_valid (c := cert_9103) (by decide)
theorem prime_9109 : Nat.Prime 9109 := prime_of_valid (c := cert_9109) (by decide)
theorem prime_9127 : Nat.Prime 9127 := prime_of_valid (c := cert_9127) (by decide)
theorem prime_9133 : Nat.Prime 9133 := prime_of_valid (c := cert_9133) (by decide)
theorem prime_9137 : Nat.Prime 9137 := prime_of_valid (c := cert_9137) (by decide)
theorem prime_9151 : Nat.Prime 9151 := prime_of_valid (c := cert_9151) (by decide)
theorem prime_9157 : Nat.Prime 9157 := prime_of_valid (c := cert_9157) (by decide)
theorem prime_9161 : Nat.Prime 9161 := prime_of_valid (c := cert_9161) (by decide)
theorem prime_9173 : Nat.Prime 9173 := prime_of_valid (c := cert_9173) (by decide)
theorem prime_9181 : Nat.Prime 9181 := prime_of_valid (c := cert_9181) (by decide)
theorem prime_9187 : Nat.Prime 9187 := prime_of_valid (c := cert_9187) (by decide)
theorem prime_9199 : Nat.Prime 9199 := prime_of_valid (c := cert_9199) (by decide)
theorem prime_9203 : Nat.Prime 9203 := prime_of_valid (c := cert_9203) (by decide)
theorem prime_9209 : Nat.Prime 9209 := prime_of_valid (c := cert_9209) (by decide)
theorem prime_9221 : Nat.Prime 9221 := prime_of_valid (c := cert_9221) (by decide)
theorem prime_9227 : Nat.Prime 9227 := prime_of_valid (c := cert_9227) (by decide)
theorem prime_9239 : Nat.Prime 9239 := prime_of_valid (c := cert_9239) (by decide)
theorem prime_9241 : Nat.Prime 9241 := prime_of_valid (c := cert_9241) (by decide)
theorem prime_9257 : Nat.Prime 9257 := prime_of_valid (c := cert_9257) (by decide)
theorem prime_9277 : Nat.Prime 9277 := prime_of_valid (c := cert_9277) (by decide)
theorem prime_9281 : Nat.Prime 9281 := prime_of_valid (c := cert_9281) (by decide)
theorem prime_9283 : Nat.Prime 9283 := prime_of_valid (c := cert_9283) (by decide)
theorem prime_9293 : Nat.Prime 9293 := prime_of_valid (c := cert_9293) (by decide)
theorem prime_9311 : Nat.Prime 9311 := prime_of_valid (c := cert_9311) (by decide)
theorem prime_9319 : Nat.Prime 9319 := prime_of_valid (c := cert_9319) (by decide)
theorem prime_9323 : Nat.Prime 9323 := prime_of_valid (c := cert_9323) (by decide)
theorem prime_9337 : Nat.Prime 9337 := prime_of_valid (c := cert_9337) (by decide)
theorem prime_9341 : Nat.Prime 9341 := prime_of_valid (c := cert_9341) (by decide)
theorem prime_9343 : Nat.Prime 9343 := prime_of_valid (c := cert_9343) (by decide)
theorem prime_9349 : Nat.Prime 9349 := prime_of_valid (c := cert_9349) (by decide)
theorem prime_9371 : Nat.Prime 9371 := prime_of_valid (c := cert_9371) (by decide)
theorem prime_9377 : Nat.Prime 9377 := prime_of_valid (c := cert_9377) (by decide)
theorem prime_9391 : Nat.Prime 9391 := prime_of_valid (c := cert_9391) (by decide)
theorem prime_9397 : Nat.Prime 9397 := prime_of_valid (c := cert_9397) (by decide)
theorem prime_9403 : Nat.Prime 9403 := prime_of_valid (c := cert_9403) (by decide)
theorem prime_9413 : Nat.Prime 9413 := prime_of_valid (c := cert_9413) (by decide)
theorem prime_9419 : Nat.Prime 9419 := prime_of_valid (c := cert_9419) (by decide)
theorem prime_9421 : Nat.Prime 9421 := prime_of_valid (c := cert_9421) (by decide)
theorem prime_9431 : Nat.Prime 9431 := prime_of_valid (c := cert_9431) (by decide)
theorem prime_9433 : Nat.Prime 9433 := prime_of_valid (c := cert_9433) (by decide)
theorem prime_9437 : Nat.Prime 9437 := prime_of_valid (c := cert_9437) (by decide)
theorem prime_9439 : Nat.Prime 9439 := prime_of_valid (c := cert_9439) (by decide)
theorem prime_9461 : Nat.Prime 9461 := prime_of_valid (c := cert_9461) (by decide)
theorem prime_9463 : Nat.Prime 9463 := prime_of_valid (c := cert_9463) (by decide)
theorem prime_9467 : Nat.Prime 9467 := prime_of_valid (c := cert_9467) (by decide)
theorem prime_9473 : Nat.Prime 9473 := prime_of_valid (c := cert_9473) (by decide)
theorem prime_9479 : Nat.Prime 9479 := prime_of_valid (c := cert_9479) (by decide)
theorem prime_9491 : Nat.Prime 9491 := prime_of_valid (c := cert_9491) (by decide)
theorem prime_9497 : Nat.Prime 9497 := prime_of_valid (c := cert_9497) (by decide)
theorem prime_9511 : Nat.Prime 9511 := prime_of_valid (c := cert_9511) (by decide)
theorem prime_9521 : Nat.Prime 9521 := prime_of_valid (c := cert_9521) (by decide)
theorem prime_9533 : Nat.Prime 9533 := prime_of_valid (c := cert_9533) (by decide)
theorem prime_9539 : Nat.Prime 9539 := prime_of_valid (c := cert_9539) (by decide)
theorem prime_9547 : Nat.Prime 9547 := prime_of_valid (c := cert_9547) (by decide)
theorem prime_9551 : Nat.Prime 9551 := prime_of_valid (c := cert_9551) (by decide)
theorem prime_9587 : Nat.Prime 9587 := prime_of_valid (c := cert_9587) (by decide)
theorem prime_9601 : Nat.Prime 9601 := prime_of_valid (c := cert_9601) (by decide)
theorem prime_9613 : Nat.Prime 9613 := prime_of_valid (c := cert_9613) (by decide)
theorem prime_9619 : Nat.Prime 9619 := prime_of_valid (c := cert_9619) (by decide)
theorem prime_9623 : Nat.Prime 9623 := prime_of_valid (c := cert_9623) (by decide)
theorem prime_9629 : Nat.Prime 9629 := prime_of_valid (c := cert_9629) (by decide)
theorem prime_9631 : Nat.Prime 9631 := prime_of_valid (c := cert_9631) (by decide)
theorem prime_9643 : Nat.Prime 9643 := prime_of_valid (c := cert_9643) (by decide)
theorem prime_9649 : Nat.Prime 9649 := prime_of_valid (c := cert_9649) (by decide)
theorem prime_9661 : Nat.Prime 9661 := prime_of_valid (c := cert_9661) (by decide)
theorem prime_9677 : Nat.Prime 9677 := prime_of_valid (c := cert_9677) (by decide)
theorem prime_9679 : Nat.Prime 9679 := prime_of_valid (c := cert_9679) (by decide)
theorem prime_9689 : Nat.Prime 9689 := prime_of_valid (c := cert_9689) (by decide)
theorem prime_9697 : Nat.Prime 9697 := prime_of_valid (c := cert_9697) (by decide)
theorem prime_9719 : Nat.Prime 9719 := prime_of_valid (c := cert_9719) (by decide)
theorem prime_9721 : Nat.Prime 9721 := prime_of_valid (c := cert_9721) (by decide)
theorem prime_9733 : Nat.Prime 9733 := prime_of_valid (c := cert_9733) (by decide)
theorem prime_9739 : Nat.Prime 9739 := prime_of_valid (c := cert_9739) (by decide)
theorem prime_9743 : Nat.Prime 9743 := prime_of_valid (c := cert_9743) (by decide)
theorem prime_9749 : Nat.Prime 9749 := prime_of_valid (c := cert_9749) (by decide)
theorem prime_9767 : Nat.Prime 9767 := prime_of_valid (c := cert_9767) (by decide)
theorem prime_9769 : Nat.Prime 9769 := prime_of_valid (c := cert_9769) (by decide)
theorem prime_9781 : Nat.Prime 9781 := prime_of_valid (c := cert_9781) (by decide)
theorem prime_9787 : Nat.Prime 9787 := prime_of_valid (c := cert_9787) (by decide)
theorem prime_9791 : Nat.Prime 9791 := prime_of_valid (c := cert_9791) (by decide)
theorem prime_9803 : Nat.Prime 9803 := prime_of_valid (c := cert_9803) (by decide)
theorem prime_9811 : Nat.Prime 9811 := prime_of_valid (c := cert_9811) (by decide)
theorem prime_9817 : Nat.Prime 9817 := prime_of_valid (c := cert_9817) (by decide)
theorem prime_9829 : Nat.Prime 9829 := prime_of_valid (c := cert_9829) (by decide)
theorem prime_9833 : Nat.Prime 9833 := prime_of_valid (c := cert_9833) (by decide)
theorem prime_9839 : Nat.Prime 9839 := prime_of_valid (c := cert_9839) (by decide)
theorem prime_9851 : Nat.Prime 9851 := prime_of_valid (c := cert_9851) (by decide)
theorem prime_9857 : Nat.Prime 9857 := prime_of_valid (c := cert_9857) (by decide)
theorem prime_9859 : Nat.Prime 9859 := prime_of_valid (c := cert_9859) (by decide)
theorem prime_9871 : Nat.Prime 9871 := prime_of_valid (c := cert_9871) (by decide)
theorem prime_9883 : Nat.Prime 9883 := prime_of_valid (c := cert_9883) (by decide)
theorem prime_9887 : Nat.Prime 9887 := prime_of_valid (c := cert_9887) (by decide)
theorem prime_9901 : Nat.Prime 9901 := prime_of_valid (c := cert_9901) (by decide)
theorem prime_9907 : Nat.Prime 9907 := prime_of_valid (c := cert_9907) (by decide)
theorem prime_9923 : Nat.Prime 9923 := prime_of_valid (c := cert_9923) (by decide)
theorem prime_9929 : Nat.Prime 9929 := prime_of_valid (c := cert_9929) (by decide)
theorem prime_9931 : Nat.Prime 9931 := prime_of_valid (c := cert_9931) (by decide)
theorem prime_9941 : Nat.Prime 9941 := prime_of_valid (c := cert_9941) (by decide)
theorem prime_9949 : Nat.Prime 9949 := prime_of_valid (c := cert_9949) (by decide)
theorem prime_9967 : Nat.Prime 9967 := prime_of_valid (c := cert_9967) (by decide)
theorem prime_9973 : Nat.Prime 9973 := prime_of_valid (c := cert_9973) (by decide)
theorem prime_10007 : Nat.Prime 10007 := prime_of_valid (c := cert_10007) (by decide)
theorem prime_10009 : Nat.Prime 10009 := prime_of_valid (c := cert_10009) (by decide)
theorem prime_10037 : Nat.Prime 10037 := prime_of_valid (c := cert_10037) (by decide)
theorem prime_10039 : Nat.Prime 10039 := prime_of_valid (c := cert_10039) (by decide)
theorem prime_10061 : Nat.Prime 10061 := prime_of_valid (c := cert_10061) (by decide)
theorem prime_10067 : Nat.Prime 10067 := prime_of_valid (c := cert_10067) (by decide)
theorem prime_10069 : Nat.Prime 10069 := prime_of_valid (c := cert_10069) (by decide)
theorem prime_10079 : Nat.Prime 10079 := prime_of_valid (c := cert_10079) (by decide)
theorem prime_10091 : Nat.Prime 10091 := prime_of_valid (c := cert_10091) (by decide)
theorem prime_10093 : Nat.Prime 10093 := prime_of_valid (c := cert_10093) (by decide)
theorem prime_10099 : Nat.Prime 10099 := prime_of_valid (c := cert_10099) (by decide)
theorem prime_10103 : Nat.Prime 10103 := prime_of_valid (c := cert_10103) (by decide)
theorem prime_10111 : Nat.Prime 10111 := prime_of_valid (c := cert_10111) (by decide)
theorem prime_10133 : Nat.Prime 10133 := prime_of_valid (c := cert_10133) (by decide)
theorem prime_10139 : Nat.Prime 10139 := prime_of_valid (c := cert_10139) (by decide)
theorem prime_10141 : Nat.Prime 10141 := prime_of_valid (c := cert_10141) (by decide)
theorem prime_10151 : Nat.Prime 10151 := prime_of_valid (c := cert_10151) (by decide)
theorem prime_10159 : Nat.Prime 10159 := prime_of_valid (c := cert_10159) (by decide)
theorem prime_10163 : Nat.Prime 10163 := prime_of_valid (c := cert_10163) (by decide)
theorem prime_10169 : Nat.Prime 10169 := prime_of_valid (c := cert_10169) (by decide)
theorem prime_10177 : Nat.Prime 10177 := prime_of_valid (c := cert_10177) (by decide)
theorem prime_10181 : Nat.Prime 10181 := prime_of_valid (c := cert_10181) (by decide)
theorem prime_10193 : Nat.Prime 10193 := prime_of_valid (c := cert_10193) (by decide)
theorem prime_10211 : Nat.Prime 10211 := prime_of_valid (c := cert_10211) (by decide)
theorem prime_10223 : Nat.Prime 10223 := prime_of_valid (c := cert_10223) (by decide)
theorem prime_10243 : Nat.Prime 10243 := prime_of_valid (c := cert_10243) (by decide)
theorem prime_10247 : Nat.Prime 10247 := prime_of_valid (c := cert_10247) (by decide)
theorem prime_10253 : Nat.Prime 10253 := prime_of_valid (c := cert_10253) (by decide)
theorem prime_10259 : Nat.Prime 10259 := prime_of_valid (c := cert_10259) (by decide)
theorem prime_10267 : Nat.Prime 10267 := prime_of_valid (c := cert_10267) (by decide)
theorem prime_10271 : Nat.Prime 10271 := prime_of_valid (c := cert_10271) (by decide)
theorem prime_10273 : Nat.Prime 10273 := prime_of_valid (c := cert_10273) (by decide)
theorem prime_10289 : Nat.Prime 10289 := prime_of_valid (c := cert_10289) (by decide)
theorem prime_10301 : Nat.Prime 10301 := prime_of_valid (c := cert_10301) (by decide)
theorem prime_10303 : Nat.Prime 10303 := prime_of_valid (c := cert_10303) (by decide)
theorem prime_10313 : Nat.Prime 10313 := prime_of_valid (c := cert_10313) (by decide)
theorem prime_10321 : Nat.Prime 10321 := prime_of_valid (c := cert_10321) (by decide)
theorem prime_10331 : Nat.Prime 10331 := prime_of_valid (c := cert_10331) (by decide)
theorem prime_10333 : Nat.Prime 10333 := prime_of_valid (c := cert_10333) (by decide)
theorem prime_10337 : Nat.Prime 10337 := prime_of_valid (c := cert_10337) (by decide)
theorem prime_10343 : Nat.Prime 10343 := prime_of_valid (c := cert_10343) (by decide)
theorem prime_10357 : Nat.Prime 10357 := prime_of_valid (c := cert_10357) (by decide)
theorem prime_10369 : Nat.Prime 10369 := prime_of_valid (c := cert_10369) (by decide)
theorem prime_10391 : Nat.Prime 10391 := prime_of_valid (c := cert_10391) (by decide)
theorem prime_10399 : Nat.Prime 10399 := prime_of_valid (c := cert_10399) (by decide)
theorem prime_10427 : Nat.Prime 10427 := prime_of_valid (c := cert_10427) (by decide)
theorem prime_10429 : Nat.Prime 10429 := prime_of_valid (c := cert_10429) (by decide)
theorem prime_10433 : Nat.Prime 10433 := prime_of_valid (c := cert_10433) (by decide)
theorem prime_10453 : Nat.Prime 10453 := prime_of_valid (c := cert_10453) (by decide)
theorem prime_10457 : Nat.Prime 10457 := prime_of_valid (c := cert_10457) (by decide)
theorem prime_10459 : Nat.Prime 10459 := prime_of_valid (c := cert_10459) (by decide)
theorem prime_10463 : Nat.Prime 10463 := prime_of_valid (c := cert_10463) (by decide)
theorem prime_10477 : Nat.Prime 10477 := prime_of_valid (c := cert_10477) (by decide)
theorem prime_10487 : Nat.Prime 10487 := prime_of_valid (c := cert_10487) (by decide)
theorem prime_10499 : Nat.Prime 10499 := prime_of_valid (c := cert_10499) (by decide)
theorem prime_10501 : Nat.Prime 10501 := prime_of_valid (c := cert_10501) (by decide)
theorem prime_10513 : Nat.Prime 10513 := prime_of_valid (c := cert_10513) (by decide)
theorem prime_10529 : Nat.Prime 10529 := prime_of_valid (c := cert_10529) (by decide)
theorem prime_10531 : Nat.Prime 10531 := prime_of_valid (c := cert_10531) (by decide)
theorem prime_10559 : Nat.Prime 10559 := prime_of_valid (c := cert_10559) (by decide)
theorem prime_10567 : Nat.Prime 10567 := prime_of_valid (c := cert_10567) (by decide)
theorem prime_10589 : Nat.Prime 10589 := prime_of_valid (c := cert_10589) (by decide)
theorem prime_10597 : Nat.Prime 10597 := prime_of_valid (c := cert_10597) (by decide)
theorem prime_10601 : Nat.Prime 10601 := prime_of_valid (c := cert_10601) (by decide)
theorem prime_10607 : Nat.Prime 10607 := prime_of_valid (c := cert_10607) (by decide)
theorem prime_10613 : Nat.Prime 10613 := prime_of_valid (c := cert_10613) (by decide)
theorem prime_10627 : Nat.Prime 10627 := prime_of_valid (c := cert_10627) (by decide)
theorem prime_10631 : Nat.Prime 10631 := prime_of_valid (c := cert_10631) (by decide)
theorem prime_10639 : Nat.Prime 10639 := prime_of_valid (c := cert_10639) (by decide)
theorem prime_10651 : Nat.Prime 10651 := prime_of_valid (c := cert_10651) (by decide)
theorem prime_10657 : Nat.Prime 10657 := prime_of_valid (c := cert_10657) (by decide)
theorem prime_10663 : Nat.Prime 10663 := prime_of_valid (c := cert_10663) (by decide)
theorem prime_10667 : Nat.Prime 10667 := prime_of_valid (c := cert_10667) (by decide)
theorem prime_10687 : Nat.Prime 10687 := prime_of_valid (c := cert_10687) (by decide)
theorem prime_10691 : Nat.Prime 10691 := prime_of_valid (c := cert_10691) (by decide)
theorem prime_10709 : Nat.Prime 10709 := prime_of_valid (c := cert_10709) (by decide)
theorem prime_10711 : Nat.Prime 10711 := prime_of_valid (c := cert_10711) (by decide)
theorem prime_10723 : Nat.Prime 10723 := prime_of_valid (c := cert_10723) (by decide)
theorem prime_10729 : Nat.Prime 10729 := prime_of_valid (c := cert_10729) (by decide)
theorem prime_10733 : Nat.Prime 10733 := prime_of_valid (c := cert_10733) (by decide)
theorem prime_10739 : Nat.Prime 10739 := prime_of_valid (c := cert_10739) (by decide)
theorem prime_10753 : Nat.Prime 10753 := prime_of_valid (c := cert_10753) (by decide)
theorem prime_10771 : Nat.Prime 10771 := prime_of_valid (c := cert_10771) (by decide)
theorem prime_10781 : Nat.Prime 10781 := prime_of_valid (c := cert_10781) (by decide)
theorem prime_10789 : Nat.Prime 10789 := prime_of_valid (c := cert_10789) (by decide)
theorem prime_10799 : Nat.Prime 10799 := prime_of_valid (c := cert_10799) (by decide)
theorem prime_10831 : Nat.Prime 10831 := prime_of_valid (c := cert_10831) (by decide)
theorem prime_10837 : Nat.Prime 10837 := prime_of_valid (c := cert_10837) (by decide)
theorem prime_10847 : Nat.Prime 10847 := prime_of_valid (c := cert_10847) (by decide)
theorem prime_10853 : Nat.Prime 10853 := prime_of_valid (c := cert_10853) (by decide)
theorem prime_10859 : Nat.Prime 10859 := prime_of_valid (c := cert_10859) (by decide)
theorem prime_10861 : Nat.Prime 10861 := prime_of_valid (c := cert_10861) (by decide)
theorem prime_10867 : Nat.Prime 10867 := prime_of_valid (c := cert_10867) (by decide)
theorem prime_10883 : Nat.Prime 10883 := prime_of_valid (c := cert_10883) (by decide)
theorem prime_10889 : Nat.Prime 10889 := prime_of_valid (c := cert_10889) (by decide)
theorem prime_10891 : Nat.Prime 10891 := prime_of_valid (c := cert_10891) (by decide)
theorem prime_10903 : Nat.Prime 10903 := prime_of_valid (c := cert_10903) (by decide)
theorem prime_10909 : Nat.Prime 10909 := prime_of_valid (c := cert_10909) (by decide)
theorem prime_10937 : Nat.Prime 10937 := prime_of_valid (c := cert_10937) (by decide)
theorem prime_10939 : Nat.Prime 10939 := prime_of_valid (c := cert_10939) (by decide)
theorem prime_10949 : Nat.Prime 10949 := prime_of_valid (c := cert_10949) (by decide)
theorem prime_10957 : Nat.Prime 10957 := prime_of_valid (c := cert_10957) (by decide)
theorem prime_10973 : Nat.Prime 10973 := prime_of_valid (c := cert_10973) (by decide)
theorem prime_10979 : Nat.Prime 10979 := prime_of_valid (c := cert_10979) (by decide)
theorem prime_10987 : Nat.Prime 10987 := prime_of_valid (c := cert_10987) (by decide)
theorem prime_10993 : Nat.Prime 10993 := prime_of_valid (c := cert_10993) (by decide)
theorem prime_11003 : Nat.Prime 11003 := prime_of_valid (c := cert_11003) (by decide)
theorem prime_11027 : Nat.Prime 11027 := prime_of_valid (c := cert_11027) (by decide)
theorem prime_11047 : Nat.Prime 11047 := prime_of_valid (c := cert_11047) (by decide)
theorem prime_11057 : Nat.Prime 11057 := prime_of_valid (c := cert_11057) (by decide)
theorem prime_11059 : Nat.Prime 11059 := prime_of_valid (c := cert_11059) (by decide)
theorem prime_11069 : Nat.Prime 11069 := prime_of_valid (c := cert_11069) (by decide)
theorem prime_11071 : Nat.Prime 11071 := prime_of_valid (c := cert_11071) (by decide)
theorem prime_11083 : Nat.Prime 11083 := prime_of_valid (c := cert_11083) (by decide)
theorem prime_11087 : Nat.Prime 11087 := prime_of_valid (c := cert_11087) (by decide)
theorem prime_11093 : Nat.Prime 11093 := prime_of_valid (c := cert_11093) (by decide)
theorem prime_11113 : Nat.Prime 11113 := prime_of_valid (c := cert_11113) (by decide)
theorem prime_11117 : Nat.Prime 11117 := prime_of_valid (c := cert_11117) (by decide)
theorem prime_11119 : Nat.Prime 11119 := prime_of_valid (c := cert_11119) (by decide)
theorem prime_11131 : Nat.Prime 11131 := prime_of_valid (c := cert_11131) (by decide)
theorem prime_11149 : Nat.Prime 11149 := prime_of_valid (c := cert_11149) (by decide)
theorem prime_11159 : Nat.Prime 11159 := prime_of_valid (c := cert_11159) (by decide)
theorem prime_11161 : Nat.Prime 11161 := prime_of_valid (c := cert_11161) (by decide)
theorem prime_11171 : Nat.Prime 11171 := prime_of_valid (c := cert_11171) (by decide)
theorem prime_11173 : Nat.Prime 11173 := prime_of_valid (c := cert_11173) (by decide)
theorem prime_11177 : Nat.Prime 11177 := prime_of_valid (c := cert_11177) (by decide)
theorem prime_11197 : Nat.Prime 11197 := prime_of_valid (c := cert_11197) (by decide)
theorem prime_11213 : Nat.Prime 11213 := prime_of_valid (c := cert_11213) (by decide)
theorem prime_11239 : Nat.Prime 11239 := prime_of_valid (c := cert_11239) (by decide)
theorem prime_11243 : Nat.Prime 11243 := prime_of_valid (c := cert_11243) (by decide)
theorem prime_11251 : Nat.Prime 11251 := prime_of_valid (c := cert_11251) (by decide)
theorem prime_11257 : Nat.Prime 11257 := prime_of_valid (c := cert_11257) (by decide)
theorem prime_11261 : Nat.Prime 11261 := prime_of_valid (c := cert_11261) (by decide)
theorem prime_11273 : Nat.Prime 11273 := prime_of_valid (c := cert_11273) (by decide)
theorem prime_11279 : Nat.Prime 11279 := prime_of_valid (c := cert_11279) (by decide)
theorem prime_11287 : Nat.Prime 11287 := prime_of_valid (c := cert_11287) (by decide)
theorem prime_11299 : Nat.Prime 11299 := prime_of_valid (c := cert_11299) (by decide)
theorem prime_11311 : Nat.Prime 11311 := prime_of_valid (c := cert_11311) (by decide)
theorem prime_11317 : Nat.Prime 11317 := prime_of_valid (c := cert_11317) (by decide)
theorem prime_11321 : Nat.Prime 11321 := prime_of_valid (c := cert_11321) (by decide)
theorem prime_11329 : Nat.Prime 11329 := prime_of_valid (c := cert_11329) (by decide)
theorem prime_11351 : Nat.Prime 11351 := prime_of_valid (c := cert_11351) (by decide)
theorem prime_11353 : Nat.Prime 11353 := prime_of_valid (c := cert_11353) (by decide)
theorem prime_11369 : Nat.Prime 11369 := prime_of_valid (c := cert_11369) (by decide)
theorem prime_11383 : Nat.Prime 11383 := prime_of_valid (c := cert_11383) (by decide)
theorem prime_11393 : Nat.Prime 11393 := prime_of_valid (c := cert_11393) (by decide)
theorem prime_11399 : Nat.Prime 11399 := prime_of_valid (c := cert_11399) (by decide)
theorem prime_11411 : Nat.Prime 11411 := prime_of_valid (c := cert_11411) (by decide)
theorem prime_11423 : Nat.Prime 11423 := prime_of_valid (c := cert_11423) (by decide)
theorem prime_11437 : Nat.Prime 11437 := prime_of_valid (c := cert_11437) (by decide)
theorem prime_11443 : Nat.Prime 11443 := prime_of_valid (c := cert_11443) (by decide)
theorem prime_11447 : Nat.Prime 11447 := prime_of_valid (c := cert_11447) (by decide)
theorem prime_11467 : Nat.Prime 11467 := prime_of_valid (c := cert_11467) (by decide)
theorem prime_11471 : Nat.Prime 11471 := prime_of_valid (c := cert_11471) (by decide)
theorem prime_11483 : Nat.Prime 11483 := prime_of_valid (c := cert_11483) (by decide)
theorem prime_11489 : Nat.Prime 11489 := prime_of_valid (c := cert_11489) (by decide)
theorem prime_11491 : Nat.Prime 11491 := prime_of_valid (c := cert_11491) (by decide)
theorem prime_11497 : Nat.Prime 11497 := prime_of_valid (c := cert_11497) (by decide)
theorem prime_11503 : Nat.Prime 11503 := prime_of_valid (c := cert_11503) (by decide)
theorem prime_11519 : Nat.Prime 11519 := prime_of_valid (c := cert_11519) (by decide)
theorem prime_11527 : Nat.Prime 11527 := prime_of_valid (c := cert_11527) (by decide)
theorem prime_11549 : Nat.Prime 11549 := prime_of_valid (c := cert_11549) (by decide)
theorem prime_11551 : Nat.Prime 11551 := prime_of_valid (c := cert_11551) (by decide)
theorem prime_11579 : Nat.Prime 11579 := prime_of_valid (c := cert_11579) (by decide)
theorem prime_11587 : Nat.Prime 11587 := prime_of_valid (c := cert_11587) (by decide)
theorem prime_11593 : Nat.Prime 11593 := prime_of_valid (c := cert_11593) (by decide)
theorem prime_11597 : Nat.Prime 11597 := prime_of_valid (c := cert_11597) (by decide)
theorem prime_11617 : Nat.Prime 11617 := prime_of_valid (c := cert_11617) (by decide)
theorem prime_11621 : Nat.Prime 11621 := prime_of_valid (c := cert_11621) (by decide)
theorem prime_11633 : Nat.Prime 11633 := prime_of_valid (c := cert_11633) (by decide)
theorem prime_11657 : Nat.Prime 11657 := prime_of_valid (c := cert_11657) (by decide)
theorem prime_11677 : Nat.Prime 11677 := prime_of_valid (c := cert_11677) (by decide)
theorem prime_11681 : Nat.Prime 11681 := prime_of_valid (c := cert_11681) (by decide)
theorem prime_11689 : Nat.Prime 11689 := prime_of_valid (c := cert_11689) (by decide)
theorem prime_11699 : Nat.Prime 11699 := prime_of_valid (c := cert_11699) (by decide)
theorem prime_11701 : Nat.Prime 11701 := prime_of_valid (c := cert_11701) (by decide)
theorem prime_11717 : Nat.Prime 11717 := prime_of_valid (c := cert_11717) (by decide)
theorem prime_11719 : Nat.Prime 11719 := prime_of_valid (c := cert_11719) (by decide)
theorem prime_11731 : Nat.Prime 11731 := prime_of_valid (c := cert_11731) (by decide)
theorem prime_11743 : Nat.Prime 11743 := prime_of_valid (c := cert_11743) (by decide)
theorem prime_11777 : Nat.Prime 11777 := prime_of_valid (c := cert_11777) (by decide)
theorem prime_11779 : Nat.Prime 11779 := prime_of_valid (c := cert_11779) (by decide)
theorem prime_11783 : Nat.Prime 11783 := prime_of_valid (c := cert_11783) (by decide)
theorem prime_11789 : Nat.Prime 11789 := prime_of_valid (c := cert_11789) (by decide)
theorem prime_11801 : Nat.Prime 11801 := prime_of_valid (c := cert_11801) (by decide)
theorem prime_11807 : Nat.Prime 11807 := prime_of_valid (c := cert_11807) (by decide)
theorem prime_11813 : Nat.Prime 11813 := prime_of_valid (c := cert_11813) (by decide)
theorem prime_11821 : Nat.Prime 11821 := prime_of_valid (c := cert_11821) (by decide)
theorem prime_11827 : Nat.Prime 11827 := prime_of_valid (c := cert_11827) (by decide)
theorem prime_11831 : Nat.Prime 11831 := prime_of_valid (c := cert_11831) (by decide)
theorem prime_11833 : Nat.Prime 11833 := prime_of_valid (c := cert_11833) (by decide)
theorem prime_11839 : Nat.Prime 11839 := prime_of_valid (c := cert_11839) (by decide)
theorem prime_11863 : Nat.Prime 11863 := prime_of_valid (c := cert_11863) (by decide)
theorem prime_11867 : Nat.Prime 11867 := prime_of_valid (c := cert_11867) (by decide)
theorem prime_11887 : Nat.Prime 11887 := prime_of_valid (c := cert_11887) (by decide)
theorem prime_11897 : Nat.Prime 11897 := prime_of_valid (c := cert_11897) (by decide)
theorem prime_11903 : Nat.Prime 11903 := prime_of_valid (c := cert_11903) (by decide)
theorem prime_11909 : Nat.Prime 11909 := prime_of_valid (c := cert_11909) (by decide)
theorem prime_11923 : Nat.Prime 11923 := prime_of_valid (c := cert_11923) (by decide)
theorem prime_11927 : Nat.Prime 11927 := prime_of_valid (c := cert_11927) (by decide)
theorem prime_11933 : Nat.Prime 11933 := prime_of_valid (c := cert_11933) (by decide)
theorem prime_11939 : Nat.Prime 11939 := prime_of_valid (c := cert_11939) (by decide)
theorem prime_11941 : Nat.Prime 11941 := prime_of_valid (c := cert_11941) (by decide)
theorem prime_11953 : Nat.Prime 11953 := prime_of_valid (c := cert_11953) (by decide)
theorem prime_11959 : Nat.Prime 11959 := prime_of_valid (c := cert_11959) (by decide)
theorem prime_11969 : Nat.Prime 11969 := prime_of_valid (c := cert_11969) (by decide)
theorem prime_11971 : Nat.Prime 11971 := prime_of_valid (c := cert_11971) (by decide)
theorem prime_11981 : Nat.Prime 11981 := prime_of_valid (c := cert_11981) (by decide)
theorem prime_11987 : Nat.Prime 11987 := prime_of_valid (c := cert_11987) (by decide)
theorem prime_12007 : Nat.Prime 12007 := prime_of_valid (c := cert_12007) (by decide)
theorem prime_12011 : Nat.Prime 12011 := prime_of_valid (c := cert_12011) (by decide)
theorem prime_12037 : Nat.Prime 12037 := prime_of_valid (c := cert_12037) (by decide)
theorem prime_12041 : Nat.Prime 12041 := prime_of_valid (c := cert_12041) (by decide)
theorem prime_12043 : Nat.Prime 12043 := prime_of_valid (c := cert_12043) (by decide)
theorem prime_12049 : Nat.Prime 12049 := prime_of_valid (c := cert_12049) (by decide)
theorem prime_12071 : Nat.Prime 12071 := prime_of_valid (c := cert_12071) (by decide)
theorem prime_12073 : Nat.Prime 12073 := prime_of_valid (c := cert_12073) (by decide)
theorem prime_12097 : Nat.Prime 12097 := prime_of_valid (c := cert_12097) (by decide)
theorem prime_12101 : Nat.Prime 12101 := prime_of_valid (c := cert_12101) (by decide)
theorem prime_12107 : Nat.Prime 12107 := prime_of_valid (c := cert_12107) (by decide)
theorem prime_12109 : Nat.Prime 12109 := prime_of_valid (c := cert_12109) (by decide)
theorem prime_12113 : Nat.Prime 12113 := prime_of_valid (c := cert_12113) (by decide)
theorem prime_12119 : Nat.Prime 12119 := prime_of_valid (c := cert_12119) (by decide)
theorem prime_12143 : Nat.Prime 12143 := prime_of_valid (c := cert_12143) (by decide)
theorem prime_12149 : Nat.Prime 12149 := prime_of_valid (c := cert_12149) (by decide)
theorem prime_12157 : Nat.Prime 12157 := prime_of_valid (c := cert_12157) (by decide)
theorem prime_12161 : Nat.Prime 12161 := prime_of_valid (c := cert_12161) (by decide)
theorem prime_12163 : Nat.Prime 12163 := prime_of_valid (c := cert_12163) (by decide)
theorem prime_12197 : Nat.Prime 12197 := prime_of_valid (c := cert_12197) (by decide)
theorem prime_12203 : Nat.Prime 12203 := prime_of_valid (c := cert_12203) (by decide)
theorem prime_12211 : Nat.Prime 12211 := prime_of_valid (c := cert_12211) (by decide)
theorem prime_12227 : Nat.Prime 12227 := prime_of_valid (c := cert_12227) (by decide)
theorem prime_12239 : Nat.Prime 12239 := prime_of_valid (c := cert_12239) (by decide)
theorem prime_12241 : Nat.Prime 12241 := prime_of_valid (c := cert_12241) (by decide)
theorem prime_12251 : Nat.Prime 12251 := prime_of_valid (c := cert_12251) (by decide)
theorem prime_12253 : Nat.Prime 12253 := prime_of_valid (c := cert_12253) (by decide)
theorem prime_12263 : Nat.Prime 12263 := prime_of_valid (c := cert_12263) (by decide)
theorem prime_12269 : Nat.Prime 12269 := prime_of_valid (c := cert_12269) (by decide)
theorem prime_12277 : Nat.Prime 12277 := prime_of_valid (c := cert_12277) (by decide)
theorem prime_12281 : Nat.Prime 12281 := prime_of_valid (c := cert_12281) (by decide)
theorem prime_12289 : Nat.Prime 12289 := prime_of_valid (c := cert_12289) (by decide)
theorem prime_12301 : Nat.Prime 12301 := prime_of_valid (c := cert_12301) (by decide)
theorem prime_12323 : Nat.Prime 12323 := prime_of_valid (c := cert_12323) (by decide)
theorem prime_12329 : Nat.Prime 12329 := prime_of_valid (c := cert_12329) (by decide)
theorem prime_12343 : Nat.Prime 12343 := prime_of_valid (c := cert_12343) (by decide)
theorem prime_12347 : Nat.Prime 12347 := prime_of_valid (c := cert_12347) (by decide)
theorem prime_12373 : Nat.Prime 12373 := prime_of_valid (c := cert_12373) (by decide)
theorem prime_12377 : Nat.Prime 12377 := prime_of_valid (c := cert_12377) (by decide)
theorem prime_12379 : Nat.Prime 12379 := prime_of_valid (c := cert_12379) (by decide)
theorem prime_12391 : Nat.Prime 12391 := prime_of_valid (c := cert_12391) (by decide)
theorem prime_12401 : Nat.Prime 12401 := prime_of_valid (c := cert_12401) (by decide)
theorem prime_12409 : Nat.Prime 12409 := prime_of_valid (c := cert_12409) (by decide)
theorem prime_12413 : Nat.Prime 12413 := prime_of_valid (c := cert_12413) (by decide)
theorem prime_12421 : Nat.Prime 12421 := prime_of_valid (c := cert_12421) (by decide)
theorem prime_12433 : Nat.Prime 12433 := prime_of_valid (c := cert_12433) (by decide)
theorem prime_12437 : Nat.Prime 12437 := prime_of_valid (c := cert_12437) (by decide)
theorem prime_12451 : Nat.Prime 12451 := prime_of_valid (c := cert_12451) (by decide)
theorem prime_12457 : Nat.Prime 12457 := prime_of_valid (c := cert_12457) (by decide)
theorem prime_12473 : Nat.Prime 12473 := prime_of_valid (c := cert_12473) (by decide)
theorem prime_12479 : Nat.Prime 12479 := prime_of_valid (c := cert_12479) (by decide)
theorem prime_12487 : Nat.Prime 12487 := prime_of_valid (c := cert_12487) (by decide)
theorem prime_12491 : Nat.Prime 12491 := prime_of_valid (c := cert_12491) (by decide)
theorem prime_12497 : Nat.Prime 12497 := prime_of_valid (c := cert_12497) (by decide)
theorem prime_12503 : Nat.Prime 12503 := prime_of_valid (c := cert_12503) (by decide)
theorem prime_12511 : Nat.Prime 12511 := prime_of_valid (c := cert_12511) (by decide)
theorem prime_12517 : Nat.Prime 12517 := prime_of_valid (c := cert_12517) (by decide)
theorem prime_12527 : Nat.Prime 12527 := prime_of_valid (c := cert_12527) (by decide)
theorem prime_12539 : Nat.Prime 12539 := prime_of_valid (c := cert_12539) (by decide)
theorem prime_12541 : Nat.Prime 12541 := prime_of_valid (c := cert_12541) (by decide)
theorem prime_12547 : Nat.Prime 12547 := prime_of_valid (c := cert_12547) (by decide)
theorem prime_12553 : Nat.Prime 12553 := prime_of_valid (c := cert_12553) (by decide)
theorem prime_12569 : Nat.Prime 12569 := prime_of_valid (c := cert_12569) (by decide)
theorem prime_12577 : Nat.Prime 12577 := prime_of_valid (c := cert_12577) (by decide)
theorem prime_12583 : Nat.Prime 12583 := prime_of_valid (c := cert_12583) (by decide)
theorem prime_12589 : Nat.Prime 12589 := prime_of_valid (c := cert_12589) (by decide)
theorem prime_12601 : Nat.Prime 12601 := prime_of_valid (c := cert_12601) (by decide)
theorem prime_12611 : Nat.Prime 12611 := prime_of_valid (c := cert_12611) (by decide)
theorem prime_12613 : Nat.Prime 12613 := prime_of_valid (c := cert_12613) (by decide)
theorem prime_12619 : Nat.Prime 12619 := prime_of_valid (c := cert_12619) (by decide)
theorem prime_12637 : Nat.Prime 12637 := prime_of_valid (c := cert_12637) (by decide)
theorem prime_12641 : Nat.Prime 12641 := prime_of_valid (c := cert_12641) (by decide)
theorem prime_12647 : Nat.Prime 12647 := prime_of_valid (c := cert_12647) (by decide)
theorem prime_12653 : Nat.Prime 12653 := prime_of_valid (c := cert_12653) (by decide)
theorem prime_12659 : Nat.Prime 12659 := prime_of_valid (c := cert_12659) (by decide)
theorem prime_12671 : Nat.Prime 12671 := prime_of_valid (c := cert_12671) (by decide)
theorem prime_12689 : Nat.Prime 12689 := prime_of_valid (c := cert_12689) (by decide)
theorem prime_12697 : Nat.Prime 12697 := prime_of_valid (c := cert_12697) (by decide)
theorem prime_12703 : Nat.Prime 12703 := prime_of_valid (c := cert_12703) (by decide)
theorem prime_12713 : Nat.Prime 12713 := prime_of_valid (c := cert_12713) (by decide)
theorem prime_12721 : Nat.Prime 12721 := prime_of_valid (c := cert_12721) (by decide)
theorem prime_12739 : Nat.Prime 12739 := prime_of_valid (c := cert_12739) (by decide)
theorem prime_12743 : Nat.Prime 12743 := prime_of_valid (c := cert_12743) (by decide)
theorem prime_12757 : Nat.Prime 12757 := prime_of_valid (c := cert_12757) (by decide)
theorem prime_12763 : Nat.Prime 12763 := prime_of_valid (c := cert_12763) (by decide)
theorem prime_12781 : Nat.Prime 12781 := prime_of_valid (c := cert_12781) (by decide)
theorem prime_12791 : Nat.Prime 12791 := prime_of_valid (c := cert_12791) (by decide)
theorem prime_12799 : Nat.Prime 12799 := prime_of_valid (c := cert_12799) (by decide)
theorem prime_12809 : Nat.Prime 12809 := prime_of_valid (c := cert_12809) (by decide)
theorem prime_12821 : Nat.Prime 12821 := prime_of_valid (c := cert_12821) (by decide)
theorem prime_12823 : Nat.Prime 12823 := prime_of_valid (c := cert_12823) (by decide)
theorem prime_12829 : Nat.Prime 12829 := prime_of_valid (c := cert_12829) (by decide)
theorem prime_12841 : Nat.Prime 12841 := prime_of_valid (c := cert_12841) (by decide)
theorem prime_12853 : Nat.Prime 12853 := prime_of_valid (c := cert_12853) (by decide)
theorem prime_12889 : Nat.Prime 12889 := prime_of_valid (c := cert_12889) (by decide)
theorem prime_12893 : Nat.Prime 12893 := prime_of_valid (c := cert_12893) (by decide)
theorem prime_12899 : Nat.Prime 12899 := prime_of_valid (c := cert_12899) (by decide)
theorem prime_12907 : Nat.Prime 12907 := prime_of_valid (c := cert_12907) (by decide)
theorem prime_12911 : Nat.Prime 12911 := prime_of_valid (c := cert_12911) (by decide)
theorem prime_12917 : Nat.Prime 12917 := prime_of_valid (c := cert_12917) (by decide)
theorem prime_12919 : Nat.Prime 12919 := prime_of_valid (c := cert_12919) (by decide)
theorem prime_12923 : Nat.Prime 12923 := prime_of_valid (c := cert_12923) (by decide)
theorem prime_12941 : Nat.Prime 12941 := prime_of_valid (c := cert_12941) (by decide)
theorem prime_12953 : Nat.Prime 12953 := prime_of_valid (c := cert_12953) (by decide)
theorem prime_12959 : Nat.Prime 12959 := prime_of_valid (c := cert_12959) (by decide)
theorem prime_12967 : Nat.Prime 12967 := prime_of_valid (c := cert_12967) (by decide)
theorem prime_12973 : Nat.Prime 12973 := prime_of_valid (c := cert_12973) (by decide)
theorem prime_12979 : Nat.Prime 12979 := prime_of_valid (c := cert_12979) (by decide)
theorem prime_12983 : Nat.Prime 12983 := prime_of_valid (c := cert_12983) (by decide)
theorem prime_13001 : Nat.Prime 13001 := prime_of_valid (c := cert_13001) (by decide)
theorem prime_13003 : Nat.Prime 13003 := prime_of_valid (c := cert_13003) (by decide)
theorem prime_13007 : Nat.Prime 13007 := prime_of_valid (c := cert_13007) (by decide)
theorem prime_13009 : Nat.Prime 13009 := prime_of_valid (c := cert_13009) (by decide)
theorem prime_13033 : Nat.Prime 13033 := prime_of_valid (c := cert_13033) (by decide)
theorem prime_13037 : Nat.Prime 13037 := prime_of_valid (c := cert_13037) (by decide)
theorem prime_13043 : Nat.Prime 13043 := prime_of_valid (c := cert_13043) (by decide)
theorem prime_13049 : Nat.Prime 13049 := prime_of_valid (c := cert_13049) (by decide)
theorem prime_13063 : Nat.Prime 13063 := prime_of_valid (c := cert_13063) (by decide)
theorem prime_13093 : Nat.Prime 13093 := prime_of_valid (c := cert_13093) (by decide)
theorem prime_13099 : Nat.Prime 13099 := prime_of_valid (c := cert_13099) (by decide)
theorem prime_13103 : Nat.Prime 13103 := prime_of_valid (c := cert_13103) (by decide)
theorem prime_13109 : Nat.Prime 13109 := prime_of_valid (c := cert_13109) (by decide)
theorem prime_13121 : Nat.Prime 13121 := prime_of_valid (c := cert_13121) (by decide)
theorem prime_13127 : Nat.Prime 13127 := prime_of_valid (c := cert_13127) (by decide)
theorem prime_13147 : Nat.Prime 13147 := prime_of_valid (c := cert_13147) (by decide)
theorem prime_13151 : Nat.Prime 13151 := prime_of_valid (c := cert_13151) (by decide)
theorem prime_13159 : Nat.Prime 13159 := prime_of_valid (c := cert_13159) (by decide)
theorem prime_13163 : Nat.Prime 13163 := prime_of_valid (c := cert_13163) (by decide)
theorem prime_13171 : Nat.Prime 13171 := prime_of_valid (c := cert_13171) (by decide)
theorem prime_13177 : Nat.Prime 13177 := prime_of_valid (c := cert_13177) (by decide)
theorem prime_13183 : Nat.Prime 13183 := prime_of_valid (c := cert_13183) (by decide)
theorem prime_13187 : Nat.Prime 13187 := prime_of_valid (c := cert_13187) (by decide)
theorem prime_13217 : Nat.Prime 13217 := prime_of_valid (c := cert_13217) (by decide)
theorem prime_13219 : Nat.Prime 13219 := prime_of_valid (c := cert_13219) (by decide)
theorem prime_13229 : Nat.Prime 13229 := prime_of_valid (c := cert_13229) (by decide)
theorem prime_13241 : Nat.Prime 13241 := prime_of_valid (c := cert_13241) (by decide)
theorem prime_13249 : Nat.Prime 13249 := prime_of_valid (c := cert_13249) (by decide)
theorem prime_13259 : Nat.Prime 13259 := prime_of_valid (c := cert_13259) (by decide)
theorem prime_13267 : Nat.Prime 13267 := prime_of_valid (c := cert_13267) (by decide)
theorem prime_13291 : Nat.Prime 13291 := prime_of_valid (c := cert_13291) (by decide)
theorem prime_13297 : Nat.Prime 13297 := prime_of_valid (c := cert_13297) (by decide)
theorem prime_13309 : Nat.Prime 13309 := prime_of_valid (c := cert_13309) (by decide)
theorem prime_13313 : Nat.Prime 13313 := prime_of_valid (c := cert_13313) (by decide)
theorem prime_13327 : Nat.Prime 13327 := prime_of_valid (c := cert_13327) (by decide)
theorem prime_13331 : Nat.Prime 13331 := prime_of_valid (c := cert_13331) (by decide)
theorem prime_13337 : Nat.Prime 13337 := prime_of_valid (c := cert_13337) (by decide)
theorem prime_13339 : Nat.Prime 13339 := prime_of_valid (c := cert_13339) (by decide)
theorem prime_13367 : Nat.Prime 13367 := prime_of_valid (c := cert_13367) (by decide)
theorem prime_13381 : Nat.Prime 13381 := prime_of_valid (c := cert_13381) (by decide)
theorem prime_13397 : Nat.Prime 13397 := prime_of_valid (c := cert_13397) (by decide)
theorem prime_13399 : Nat.Prime 13399 := prime_of_valid (c := cert_13399) (by decide)
theorem prime_13411 : Nat.Prime 13411 := prime_of_valid (c := cert_13411) (by decide)
theorem prime_13417 : Nat.Prime 13417 := prime_of_valid (c := cert_13417) (by decide)
theorem prime_13421 : Nat.Prime 13421 := prime_of_valid (c := cert_13421) (by decide)
theorem prime_13441 : Nat.Prime 13441 := prime_of_valid (c := cert_13441) (by decide)
theorem prime_13451 : Nat.Prime 13451 := prime_of_valid (c := cert_13451) (by decide)
theorem prime_13457 : Nat.Prime 13457 := prime_of_valid (c := cert_13457) (by decide)
theorem prime_13463 : Nat.Prime 13463 := prime_of_valid (c := cert_13463) (by decide)
theorem prime_13469 : Nat.Prime 13469 := prime_of_valid (c := cert_13469) (by decide)
theorem prime_13477 : Nat.Prime 13477 := prime_of_valid (c := cert_13477) (by decide)
theorem prime_13487 : Nat.Prime 13487 := prime_of_valid (c := cert_13487) (by decide)
theorem prime_13499 : Nat.Prime 13499 := prime_of_valid (c := cert_13499) (by decide)
theorem prime_13513 : Nat.Prime 13513 := prime_of_valid (c := cert_13513) (by decide)
theorem prime_13523 : Nat.Prime 13523 := prime_of_valid (c := cert_13523) (by decide)
theorem prime_13537 : Nat.Prime 13537 := prime_of_valid (c := cert_13537) (by decide)
theorem prime_13553 : Nat.Prime 13553 := prime_of_valid (c := cert_13553) (by decide)
theorem prime_13567 : Nat.Prime 13567 := prime_of_valid (c := cert_13567) (by decide)
theorem prime_13577 : Nat.Prime 13577 := prime_of_valid (c := cert_13577) (by decide)
theorem prime_13591 : Nat.Prime 13591 := prime_of_valid (c := cert_13591) (by decide)
theorem prime_13597 : Nat.Prime 13597 := prime_of_valid (c := cert_13597) (by decide)
theorem prime_13613 : Nat.Prime 13613 := prime_of_valid (c := cert_13613) (by decide)
theorem prime_13619 : Nat.Prime 13619 := prime_of_valid (c := cert_13619) (by decide)
theorem prime_13627 : Nat.Prime 13627 := prime_of_valid (c := cert_13627) (by decide)
theorem prime_13633 : Nat.Prime 13633 := prime_of_valid (c := cert_13633) (by decide)
theorem prime_13649 : Nat.Prime 13649 := prime_of_valid (c := cert_13649) (by decide)
theorem prime_13669 : Nat.Prime 13669 := prime_of_valid (c := cert_13669) (by decide)
theorem prime_13679 : Nat.Prime 13679 := prime_of_valid (c := cert_13679) (by decide)
theorem prime_13681 : Nat.Prime 13681 := prime_of_valid (c := cert_13681) (by decide)
theorem prime_13687 : Nat.Prime 13687 := prime_of_valid (c := cert_13687) (by decide)
theorem prime_13691 : Nat.Prime 13691 := prime_of_valid (c := cert_13691) (by decide)
theorem prime_13693 : Nat.Prime 13693 := prime_of_valid (c := cert_13693) (by decide)
theorem prime_13697 : Nat.Prime 13697 := prime_of_valid (c := cert_13697) (by decide)
theorem prime_13709 : Nat.Prime 13709 := prime_of_valid (c := cert_13709) (by decide)
theorem prime_13711 : Nat.Prime 13711 := prime_of_valid (c := cert_13711) (by decide)
theorem prime_13721 : Nat.Prime 13721 := prime_of_valid (c := cert_13721) (by decide)
theorem prime_13723 : Nat.Prime 13723 := prime_of_valid (c := cert_13723) (by decide)
theorem prime_13729 : Nat.Prime 13729 := prime_of_valid (c := cert_13729) (by decide)
theorem prime_13751 : Nat.Prime 13751 := prime_of_valid (c := cert_13751) (by decide)
theorem prime_13757 : Nat.Prime 13757 := prime_of_valid (c := cert_13757) (by decide)
theorem prime_13759 : Nat.Prime 13759 := prime_of_valid (c := cert_13759) (by decide)
theorem prime_13763 : Nat.Prime 13763 := prime_of_valid (c := cert_13763) (by decide)
theorem prime_13781 : Nat.Prime 13781 := prime_of_valid (c := cert_13781) (by decide)
theorem prime_13789 : Nat.Prime 13789 := prime_of_valid (c := cert_13789) (by decide)
theorem prime_13799 : Nat.Prime 13799 := prime_of_valid (c := cert_13799) (by decide)
theorem prime_13807 : Nat.Prime 13807 := prime_of_valid (c := cert_13807) (by decide)
theorem prime_13829 : Nat.Prime 13829 := prime_of_valid (c := cert_13829) (by decide)
theorem prime_13831 : Nat.Prime 13831 := prime_of_valid (c := cert_13831) (by decide)
theorem prime_13841 : Nat.Prime 13841 := prime_of_valid (c := cert_13841) (by decide)
theorem prime_13859 : Nat.Prime 13859 := prime_of_valid (c := cert_13859) (by decide)
theorem prime_13873 : Nat.Prime 13873 := prime_of_valid (c := cert_13873) (by decide)
theorem prime_13877 : Nat.Prime 13877 := prime_of_valid (c := cert_13877) (by decide)
theorem prime_13879 : Nat.Prime 13879 := prime_of_valid (c := cert_13879) (by decide)
theorem prime_13883 : Nat.Prime 13883 := prime_of_valid (c := cert_13883) (by decide)
theorem prime_13901 : Nat.Prime 13901 := prime_of_valid (c := cert_13901) (by decide)
theorem prime_13903 : Nat.Prime 13903 := prime_of_valid (c := cert_13903) (by decide)
theorem prime_13907 : Nat.Prime 13907 := prime_of_valid (c := cert_13907) (by decide)
theorem prime_13913 : Nat.Prime 13913 := prime_of_valid (c := cert_13913) (by decide)
theorem prime_13921 : Nat.Prime 13921 := prime_of_valid (c := cert_13921) (by decide)
theorem prime_13931 : Nat.Prime 13931 := prime_of_valid (c := cert_13931) (by decide)
theorem prime_13933 : Nat.Prime 13933 := prime_of_valid (c := cert_13933) (by decide)
theorem prime_13963 : Nat.Prime 13963 := prime_of_valid (c := cert_13963) (by decide)
theorem prime_13967 : Nat.Prime 13967 := prime_of_valid (c := cert_13967) (by decide)
theorem prime_13997 : Nat.Prime 13997 := prime_of_valid (c := cert_13997) (by decide)
theorem prime_13999 : Nat.Prime 13999 := prime_of_valid (c := cert_13999) (by decide)
theorem prime_14009 : Nat.Prime 14009 := prime_of_valid (c := cert_14009) (by decide)
theorem prime_14011 : Nat.Prime 14011 := prime_of_valid (c := cert_14011) (by decide)
theorem prime_14029 : Nat.Prime 14029 := prime_of_valid (c := cert_14029) (by decide)
theorem prime_14033 : Nat.Prime 14033 := prime_of_valid (c := cert_14033) (by decide)
theorem prime_14051 : Nat.Prime 14051 := prime_of_valid (c := cert_14051) (by decide)
theorem prime_14057 : Nat.Prime 14057 := prime_of_valid (c := cert_14057) (by decide)
theorem prime_14071 : Nat.Prime 14071 := prime_of_valid (c := cert_14071) (by decide)
theorem prime_14081 : Nat.Prime 14081 := prime_of_valid (c := cert_14081) (by decide)
theorem prime_14083 : Nat.Prime 14083 := prime_of_valid (c := cert_14083) (by decide)
theorem prime_14087 : Nat.Prime 14087 := prime_of_valid (c := cert_14087) (by decide)
theorem prime_14107 : Nat.Prime 14107 := prime_of_valid (c := cert_14107) (by decide)
theorem prime_14143 : Nat.Prime 14143 := prime_of_valid (c := cert_14143) (by decide)
theorem prime_14149 : Nat.Prime 14149 := prime_of_valid (c := cert_14149) (by decide)
theorem prime_14153 : Nat.Prime 14153 := prime_of_valid (c := cert_14153) (by decide)
theorem prime_14159 : Nat.Prime 14159 := prime_of_valid (c := cert_14159) (by decide)
theorem prime_14173 : Nat.Prime 14173 := prime_of_valid (c := cert_14173) (by decide)
theorem prime_14177 : Nat.Prime 14177 := prime_of_valid (c := cert_14177) (by decide)
theorem prime_14197 : Nat.Prime 14197 := prime_of_valid (c := cert_14197) (by decide)
theorem prime_14207 : Nat.Prime 14207 := prime_of_valid (c := cert_14207) (by decide)
theorem prime_14221 : Nat.Prime 14221 := prime_of_valid (c := cert_14221) (by decide)
theorem prime_14243 : Nat.Prime 14243 := prime_of_valid (c := cert_14243) (by decide)
theorem prime_14249 : Nat.Prime 14249 := prime_of_valid (c := cert_14249) (by decide)
theorem prime_14251 : Nat.Prime 14251 := prime_of_valid (c := cert_14251) (by decide)
theorem prime_14281 : Nat.Prime 14281 := prime_of_valid (c := cert_14281) (by decide)
theorem prime_14293 : Nat.Prime 14293 := prime_of_valid (c := cert_14293) (by decide)
theorem prime_14303 : Nat.Prime 14303 := prime_of_valid (c := cert_14303) (by decide)
theorem prime_14321 : Nat.Prime 14321 := prime_of_valid (c := cert_14321) (by decide)
theorem prime_14323 : Nat.Prime 14323 := prime_of_valid (c := cert_14323) (by decide)
theorem prime_14327 : Nat.Prime 14327 := prime_of_valid (c := cert_14327) (by decide)
theorem prime_14341 : Nat.Prime 14341 := prime_of_valid (c := cert_14341) (by decide)
theorem prime_14347 : Nat.Prime 14347 := prime_of_valid (c := cert_14347) (by decide)
theorem prime_14369 : Nat.Prime 14369 := prime_of_valid (c := cert_14369) (by decide)
theorem prime_14387 : Nat.Prime 14387 := prime_of_valid (c := cert_14387) (by decide)
theorem prime_14389 : Nat.Prime 14389 := prime_of_valid (c := cert_14389) (by decide)
theorem prime_14401 : Nat.Prime 14401 := prime_of_valid (c := cert_14401) (by decide)
theorem prime_14407 : Nat.Prime 14407 := prime_of_valid (c := cert_14407) (by decide)
theorem prime_14411 : Nat.Prime 14411 := prime_of_valid (c := cert_14411) (by decide)
theorem prime_14419 : Nat.Prime 14419 := prime_of_valid (c := cert_14419) (by decide)
theorem prime_14423 : Nat.Prime 14423 := prime_of_valid (c := cert_14423) (by decide)
theorem prime_14431 : Nat.Prime 14431 := prime_of_valid (c := cert_14431) (by decide)
theorem prime_14437 : Nat.Prime 14437 := prime_of_valid (c := cert_14437) (by decide)
theorem prime_14447 : Nat.Prime 14447 := prime_of_valid (c := cert_14447) (by decide)
theorem prime_14449 : Nat.Prime 14449 := prime_of_valid (c := cert_14449) (by decide)
theorem prime_14461 : Nat.Prime 14461 := prime_of_valid (c := cert_14461) (by decide)
theorem prime_14479 : Nat.Prime 14479 := prime_of_valid (c := cert_14479) (by decide)
theorem prime_14489 : Nat.Prime 14489 := prime_of_valid (c := cert_14489) (by decide)
theorem prime_14503 : Nat.Prime 14503 := prime_of_valid (c := cert_14503) (by decide)
theorem prime_14519 : Nat.Prime 14519 := prime_of_valid (c := cert_14519) (by decide)
theorem prime_14533 : Nat.Prime 14533 := prime_of_valid (c := cert_14533) (by decide)
theorem prime_14537 : Nat.Prime 14537 := prime_of_valid (c := cert_14537) (by decide)
theorem prime_14543 : Nat.Prime 14543 := prime_of_valid (c := cert_14543) (by decide)
theorem prime_14549 : Nat.Prime 14549 := prime_of_valid (c := cert_14549) (by decide)
theorem prime_14551 : Nat.Prime 14551 := prime_of_valid (c := cert_14551) (by decide)
theorem prime_14557 : Nat.Prime 14557 := prime_of_valid (c := cert_14557) (by decide)
theorem prime_14561 : Nat.Prime 14561 := prime_of_valid (c := cert_14561) (by decide)
theorem prime_14563 : Nat.Prime 14563 := prime_of_valid (c := cert_14563) (by decide)
theorem prime_14591 : Nat.Prime 14591 := prime_of_valid (c := cert_14591) (by decide)
theorem prime_14593 : Nat.Prime 14593 := prime_of_valid (c := cert_14593) (by decide)
theorem prime_14621 : Nat.Prime 14621 := prime_of_valid (c := cert_14621) (by decide)
theorem prime_14627 : Nat.Prime 14627 := prime_of_valid (c := cert_14627) (by decide)
theorem prime_14629 : Nat.Prime 14629 := prime_of_valid (c := cert_14629) (by decide)
theorem prime_14633 : Nat.Prime 14633 := prime_of_valid (c := cert_14633) (by decide)
theorem prime_14639 : Nat.Prime 14639 := prime_of_valid (c := cert_14639) (by decide)
theorem prime_14653 : Nat.Prime 14653 := prime_of_valid (c := cert_14653) (by decide)
theorem prime_14657 : Nat.Prime 14657 := prime_of_valid (c := cert_14657) (by decide)
theorem prime_14669 : Nat.Prime 14669 := prime_of_valid (c := cert_14669) (by decide)
theorem prime_14683 : Nat.Prime 14683 := prime_of_valid (c := cert_14683) (by decide)
theorem prime_14699 : Nat.Prime 14699 := prime_of_valid (c := cert_14699) (by decide)
theorem prime_14713 : Nat.Prime 14713 := prime_of_valid (c := cert_14713) (by decide)
theorem prime_14717 : Nat.Prime 14717 := prime_of_valid (c := cert_14717) (by decide)
theorem prime_14723 : Nat.Prime 14723 := prime_of_valid (c := cert_14723) (by decide)
theorem prime_14731 : Nat.Prime 14731 := prime_of_valid (c := cert_14731) (by decide)
theorem prime_14737 : Nat.Prime 14737 := prime_of_valid (c := cert_14737) (by decide)
theorem prime_14741 : Nat.Prime 14741 := prime_of_valid (c := cert_14741) (by decide)
theorem prime_14747 : Nat.Prime 14747 := prime_of_valid (c := cert_14747) (by decide)
theorem prime_14753 : Nat.Prime 14753 := prime_of_valid (c := cert_14753) (by decide)
theorem prime_14759 : Nat.Prime 14759 := prime_of_valid (c := cert_14759) (by decide)
theorem prime_14767 : Nat.Prime 14767 := prime_of_valid (c := cert_14767) (by decide)
theorem prime_14771 : Nat.Prime 14771 := prime_of_valid (c := cert_14771) (by decide)
theorem prime_14779 : Nat.Prime 14779 := prime_of_valid (c := cert_14779) (by decide)
theorem prime_14783 : Nat.Prime 14783 := prime_of_valid (c := cert_14783) (by decide)
theorem prime_14797 : Nat.Prime 14797 := prime_of_valid (c := cert_14797) (by decide)
theorem prime_14813 : Nat.Prime 14813 := prime_of_valid (c := cert_14813) (by decide)
theorem prime_14821 : Nat.Prime 14821 := prime_of_valid (c := cert_14821) (by decide)
theorem prime_14827 : Nat.Prime 14827 := prime_of_valid (c := cert_14827) (by decide)
theorem prime_14831 : Nat.Prime 14831 := prime_of_valid (c := cert_14831) (by decide)
theorem prime_14843 : Nat.Prime 14843 := prime_of_valid (c := cert_14843) (by decide)
theorem prime_14851 : Nat.Prime 14851 := prime_of_valid (c := cert_14851) (by decide)
theorem prime_14867 : Nat.Prime 14867 := prime_of_valid (c := cert_14867) (by decide)
theorem prime_14869 : Nat.Prime 14869 := prime_of_valid (c := cert_14869) (by decide)
theorem prime_14879 : Nat.Prime 14879 := prime_of_valid (c := cert_14879) (by decide)
theorem prime_14887 : Nat.Prime 14887 := prime_of_valid (c := cert_14887) (by decide)
theorem prime_14891 : Nat.Prime 14891 := prime_of_valid (c := cert_14891) (by decide)
theorem prime_14897 : Nat.Prime 14897 := prime_of_valid (c := cert_14897) (by decide)
theorem prime_14923 : Nat.Prime 14923 := prime_of_valid (c := cert_14923) (by decide)
theorem prime_14929 : Nat.Prime 14929 := prime_of_valid (c := cert_14929) (by decide)
theorem prime_14939 : Nat.Prime 14939 := prime_of_valid (c := cert_14939) (by decide)
theorem prime_14947 : Nat.Prime 14947 := prime_of_valid (c := cert_14947) (by decide)
theorem prime_14951 : Nat.Prime 14951 := prime_of_valid (c := cert_14951) (by decide)
theorem prime_14957 : Nat.Prime 14957 := prime_of_valid (c := cert_14957) (by decide)
theorem prime_14969 : Nat.Prime 14969 := prime_of_valid (c := cert_14969) (by decide)
theorem prime_14983 : Nat.Prime 14983 := prime_of_valid (c := cert_14983) (by decide)
theorem prime_15013 : Nat.Prime 15013 := prime_of_valid (c := cert_15013) (by decide)
theorem prime_15017 : Nat.Prime 15017 := prime_of_valid (c := cert_15017) (by decide)
theorem prime_15031 : Nat.Prime 15031 := prime_of_valid (c := cert_15031) (by decide)
theorem prime_15053 : Nat.Prime 15053 := prime_of_valid (c := cert_15053) (by decide)
theorem prime_15061 : Nat.Prime 15061 := prime_of_valid (c := cert_15061) (by decide)
theorem prime_15073 : Nat.Prime 15073 := prime_of_valid (c := cert_15073) (by decide)
theorem prime_15077 : Nat.Prime 15077 := prime_of_valid (c := cert_15077) (by decide)
theorem prime_15083 : Nat.Prime 15083 := prime_of_valid (c := cert_15083) (by decide)
theorem prime_15091 : Nat.Prime 15091 := prime_of_valid (c := cert_15091) (by decide)
theorem prime_15101 : Nat.Prime 15101 := prime_of_valid (c := cert_15101) (by decide)
theorem prime_15107 : Nat.Prime 15107 := prime_of_valid (c := cert_15107) (by decide)
theorem prime_15121 : Nat.Prime 15121 := prime_of_valid (c := cert_15121) (by decide)
theorem prime_15131 : Nat.Prime 15131 := prime_of_valid (c := cert_15131) (by decide)
theorem prime_15137 : Nat.Prime 15137 := prime_of_valid (c := cert_15137) (by decide)
theorem prime_15139 : Nat.Prime 15139 := prime_of_valid (c := cert_15139) (by decide)
theorem prime_15149 : Nat.Prime 15149 := prime_of_valid (c := cert_15149) (by decide)
theorem prime_15161 : Nat.Prime 15161 := prime_of_valid (c := cert_15161) (by decide)
theorem prime_15173 : Nat.Prime 15173 := prime_of_valid (c := cert_15173) (by decide)
theorem prime_15187 : Nat.Prime 15187 := prime_of_valid (c := cert_15187) (by decide)
theorem prime_15193 : Nat.Prime 15193 := prime_of_valid (c := cert_15193) (by decide)
theorem prime_15199 : Nat.Prime 15199 := prime_of_valid (c := cert_15199) (by decide)
theorem prime_15217 : Nat.Prime 15217 := prime_of_valid (c := cert_15217) (by decide)
theorem prime_15227 : Nat.Prime 15227 := prime_of_valid (c := cert_15227) (by decide)
theorem prime_15233 : Nat.Prime 15233 := prime_of_valid (c := cert_15233) (by decide)
theorem prime_15241 : Nat.Prime 15241 := prime_of_valid (c := cert_15241) (by decide)
theorem prime_15259 : Nat.Prime 15259 := prime_of_valid (c := cert_15259) (by decide)
theorem prime_15263 : Nat.Prime 15263 := prime_of_valid (c := cert_15263) (by decide)
theorem prime_15269 : Nat.Prime 15269 := prime_of_valid (c := cert_15269) (by decide)
theorem prime_15271 : Nat.Prime 15271 := prime_of_valid (c := cert_15271) (by decide)
theorem prime_15277 : Nat.Prime 15277 := prime_of_valid (c := cert_15277) (by decide)
theorem prime_15287 : Nat.Prime 15287 := prime_of_valid (c := cert_15287) (by decide)
theorem prime_15289 : Nat.Prime 15289 := prime_of_valid (c := cert_15289) (by decide)
theorem prime_15299 : Nat.Prime 15299 := prime_of_valid (c := cert_15299) (by decide)
theorem prime_15307 : Nat.Prime 15307 := prime_of_valid (c := cert_15307) (by decide)
theorem prime_15313 : Nat.Prime 15313 := prime_of_valid (c := cert_15313) (by decide)
theorem prime_15319 : Nat.Prime 15319 := prime_of_valid (c := cert_15319) (by decide)
theorem prime_15329 : Nat.Prime 15329 := prime_of_valid (c := cert_15329) (by decide)
theorem prime_15331 : Nat.Prime 15331 := prime_of_valid (c := cert_15331) (by decide)
theorem prime_15349 : Nat.Prime 15349 := prime_of_valid (c := cert_15349) (by decide)
theorem prime_15359 : Nat.Prime 15359 := prime_of_valid (c := cert_15359) (by decide)
theorem prime_15361 : Nat.Prime 15361 := prime_of_valid (c := cert_15361) (by decide)
theorem prime_15373 : Nat.Prime 15373 := prime_of_valid (c := cert_15373) (by decide)
theorem prime_15377 : Nat.Prime 15377 := prime_of_valid (c := cert_15377) (by decide)
theorem prime_15383 : Nat.Prime 15383 := prime_of_valid (c := cert_15383) (by decide)
theorem prime_15391 : Nat.Prime 15391 := prime_of_valid (c := cert_15391) (by decide)
theorem prime_15401 : Nat.Prime 15401 := prime_of_valid (c := cert_15401) (by decide)
theorem prime_15413 : Nat.Prime 15413 := prime_of_valid (c := cert_15413) (by decide)
theorem prime_15427 : Nat.Prime 15427 := prime_of_valid (c := cert_15427) (by decide)
theorem prime_15439 : Nat.Prime 15439 := prime_of_valid (c := cert_15439) (by decide)
theorem prime_15443 : Nat.Prime 15443 := prime_of_valid (c := cert_15443) (by decide)
theorem prime_15451 : Nat.Prime 15451 := prime_of_valid (c := cert_15451) (by decide)
theorem prime_15461 : Nat.Prime 15461 := prime_of_valid (c := cert_15461) (by decide)
theorem prime_15467 : Nat.Prime 15467 := prime_of_valid (c := cert_15467) (by decide)
theorem prime_15473 : Nat.Prime 15473 := prime_of_valid (c := cert_15473) (by decide)
theorem prime_15493 : Nat.Prime 15493 := prime_of_valid (c := cert_15493) (by decide)
theorem prime_15497 : Nat.Prime 15497 := prime_of_valid (c := cert_15497) (by decide)
theorem prime_15511 : Nat.Prime 15511 := prime_of_valid (c := cert_15511) (by decide)
theorem prime_15527 : Nat.Prime 15527 := prime_of_valid (c := cert_15527) (by decide)
theorem prime_15541 : Nat.Prime 15541 := prime_of_valid (c := cert_15541) (by decide)
theorem prime_15551 : Nat.Prime 15551 := prime_of_valid (c := cert_15551) (by decide)
theorem prime_15559 : Nat.Prime 15559 := prime_of_valid (c := cert_15559) (by decide)
theorem prime_15569 : Nat.Prime 15569 := prime_of_valid (c := cert_15569) (by decide)
theorem prime_15581 : Nat.Prime 15581 := prime_of_valid (c := cert_15581) (by decide)
theorem prime_15583 : Nat.Prime 15583 := prime_of_valid (c := cert_15583) (by decide)
theorem prime_15601 : Nat.Prime 15601 := prime_of_valid (c := cert_15601) (by decide)
theorem prime_15607 : Nat.Prime 15607 := prime_of_valid (c := cert_15607) (by decide)
theorem prime_15619 : Nat.Prime 15619 := prime_of_valid (c := cert_15619) (by decide)
theorem prime_15629 : Nat.Prime 15629 := prime_of_valid (c := cert_15629) (by decide)
theorem prime_15641 : Nat.Prime 15641 := prime_of_valid (c := cert_15641) (by decide)
theorem prime_15643 : Nat.Prime 15643 := prime_of_valid (c := cert_15643) (by decide)
theorem prime_15647 : Nat.Prime 15647 := prime_of_valid (c := cert_15647) (by decide)
theorem prime_15649 : Nat.Prime 15649 := prime_of_valid (c := cert_15649) (by decide)
theorem prime_15661 : Nat.Prime 15661 := prime_of_valid (c := cert_15661) (by decide)
theorem prime_15667 : Nat.Prime 15667 := prime_of_valid (c := cert_15667) (by decide)
theorem prime_15671 : Nat.Prime 15671 := prime_of_valid (c := cert_15671) (by decide)
theorem prime_15679 : Nat.Prime 15679 := prime_of_valid (c := cert_15679) (by decide)
theorem prime_15683 : Nat.Prime 15683 := prime_of_valid (c := cert_15683) (by decide)
theorem prime_15727 : Nat.Prime 15727 := prime_of_valid (c := cert_15727) (by decide)
theorem prime_15731 : Nat.Prime 15731 := prime_of_valid (c := cert_15731) (by decide)
theorem prime_15733 : Nat.Prime 15733 := prime_of_valid (c := cert_15733) (by decide)
theorem prime_15737 : Nat.Prime 15737 := prime_of_valid (c := cert_15737) (by decide)
theorem prime_15739 : Nat.Prime 15739 := prime_of_valid (c := cert_15739) (by decide)
theorem prime_15749 : Nat.Prime 15749 := prime_of_valid (c := cert_15749) (by decide)
theorem prime_15761 : Nat.Prime 15761 := prime_of_valid (c := cert_15761) (by decide)
theorem prime_15767 : Nat.Prime 15767 := prime_of_valid (c := cert_15767) (by decide)
theorem prime_15773 : Nat.Prime 15773 := prime_of_valid (c := cert_15773) (by decide)
theorem prime_15787 : Nat.Prime 15787 := prime_of_valid (c := cert_15787) (by decide)
theorem prime_15791 : Nat.Prime 15791 := prime_of_valid (c := cert_15791) (by decide)
theorem prime_15797 : Nat.Prime 15797 := prime_of_valid (c := cert_15797) (by decide)
theorem prime_15803 : Nat.Prime 15803 := prime_of_valid (c := cert_15803) (by decide)
theorem prime_15809 : Nat.Prime 15809 := prime_of_valid (c := cert_15809) (by decide)
theorem prime_15817 : Nat.Prime 15817 := prime_of_valid (c := cert_15817) (by decide)
theorem prime_15823 : Nat.Prime 15823 := prime_of_valid (c := cert_15823) (by decide)
theorem prime_15859 : Nat.Prime 15859 := prime_of_valid (c := cert_15859) (by decide)
theorem prime_15877 : Nat.Prime 15877 := prime_of_valid (c := cert_15877) (by decide)
theorem prime_15881 : Nat.Prime 15881 := prime_of_valid (c := cert_15881) (by decide)
theorem prime_15887 : Nat.Prime 15887 := prime_of_valid (c := cert_15887) (by decide)
theorem prime_15889 : Nat.Prime 15889 := prime_of_valid (c := cert_15889) (by decide)
theorem prime_15901 : Nat.Prime 15901 := prime_of_valid (c := cert_15901) (by decide)
theorem prime_15907 : Nat.Prime 15907 := prime_of_valid (c := cert_15907) (by decide)
theorem prime_15913 : Nat.Prime 15913 := prime_of_valid (c := cert_15913) (by decide)
theorem prime_15919 : Nat.Prime 15919 := prime_of_valid (c := cert_15919) (by decide)
theorem prime_15923 : Nat.Prime 15923 := prime_of_valid (c := cert_15923) (by decide)
theorem prime_15937 : Nat.Prime 15937 := prime_of_valid (c := cert_15937) (by decide)
theorem prime_15959 : Nat.Prime 15959 := prime_of_valid (c := cert_15959) (by decide)
theorem prime_15971 : Nat.Prime 15971 := prime_of_valid (c := cert_15971) (by decide)
theorem prime_15973 : Nat.Prime 15973 := prime_of_valid (c := cert_15973) (by decide)
theorem prime_15991 : Nat.Prime 15991 := prime_of_valid (c := cert_15991) (by decide)
theorem prime_16001 : Nat.Prime 16001 := prime_of_valid (c := cert_16001) (by decide)
theorem prime_16007 : Nat.Prime 16007 := prime_of_valid (c := cert_16007) (by decide)
theorem prime_16033 : Nat.Prime 16033 := prime_of_valid (c := cert_16033) (by decide)
theorem prime_16057 : Nat.Prime 16057 := prime_of_valid (c := cert_16057) (by decide)
theorem prime_16061 : Nat.Prime 16061 := prime_of_valid (c := cert_16061) (by decide)
theorem prime_16063 : Nat.Prime 16063 := prime_of_valid (c := cert_16063) (by decide)
theorem prime_16067 : Nat.Prime 16067 := prime_of_valid (c := cert_16067) (by decide)
theorem prime_16069 : Nat.Prime 16069 := prime_of_valid (c := cert_16069) (by decide)
theorem prime_16073 : Nat.Prime 16073 := prime_of_valid (c := cert_16073) (by decide)
theorem prime_16087 : Nat.Prime 16087 := prime_of_valid (c := cert_16087) (by decide)
theorem prime_16091 : Nat.Prime 16091 := prime_of_valid (c := cert_16091) (by decide)
theorem prime_16097 : Nat.Prime 16097 := prime_of_valid (c := cert_16097) (by decide)
theorem prime_16103 : Nat.Prime 16103 := prime_of_valid (c := cert_16103) (by decide)
theorem prime_16111 : Nat.Prime 16111 := prime_of_valid (c := cert_16111) (by decide)
theorem prime_16127 : Nat.Prime 16127 := prime_of_valid (c := cert_16127) (by decide)
theorem prime_16139 : Nat.Prime 16139 := prime_of_valid (c := cert_16139) (by decide)
theorem prime_16141 : Nat.Prime 16141 := prime_of_valid (c := cert_16141) (by decide)
theorem prime_16183 : Nat.Prime 16183 := prime_of_valid (c := cert_16183) (by decide)
theorem prime_16187 : Nat.Prime 16187 := prime_of_valid (c := cert_16187) (by decide)
theorem prime_16189 : Nat.Prime 16189 := prime_of_valid (c := cert_16189) (by decide)
theorem prime_16193 : Nat.Prime 16193 := prime_of_valid (c := cert_16193) (by decide)
theorem prime_16217 : Nat.Prime 16217 := prime_of_valid (c := cert_16217) (by decide)
theorem prime_16223 : Nat.Prime 16223 := prime_of_valid (c := cert_16223) (by decide)
theorem prime_16229 : Nat.Prime 16229 := prime_of_valid (c := cert_16229) (by decide)
theorem prime_16231 : Nat.Prime 16231 := prime_of_valid (c := cert_16231) (by decide)
theorem prime_16249 : Nat.Prime 16249 := prime_of_valid (c := cert_16249) (by decide)
theorem prime_16253 : Nat.Prime 16253 := prime_of_valid (c := cert_16253) (by decide)
theorem prime_16267 : Nat.Prime 16267 := prime_of_valid (c := cert_16267) (by decide)
theorem prime_16273 : Nat.Prime 16273 := prime_of_valid (c := cert_16273) (by decide)
theorem prime_16301 : Nat.Prime 16301 := prime_of_valid (c := cert_16301) (by decide)
theorem prime_16319 : Nat.Prime 16319 := prime_of_valid (c := cert_16319) (by decide)
theorem prime_16333 : Nat.Prime 16333 := prime_of_valid (c := cert_16333) (by decide)
theorem prime_16339 : Nat.Prime 16339 := prime_of_valid (c := cert_16339) (by decide)
theorem prime_16349 : Nat.Prime 16349 := prime_of_valid (c := cert_16349) (by decide)
theorem prime_16361 : Nat.Prime 16361 := prime_of_valid (c := cert_16361) (by decide)
theorem prime_16363 : Nat.Prime 16363 := prime_of_valid (c := cert_16363) (by decide)
theorem prime_16369 : Nat.Prime 16369 := prime_of_valid (c := cert_16369) (by decide)
theorem prime_16381 : Nat.Prime 16381 := prime_of_valid (c := cert_16381) (by decide)
theorem prime_16411 : Nat.Prime 16411 := prime_of_valid (c := cert_16411) (by decide)
theorem prime_16417 : Nat.Prime 16417 := prime_of_valid (c := cert_16417) (by decide)
theorem prime_16421 : Nat.Prime 16421 := prime_of_valid (c := cert_16421) (by decide)
theorem prime_16427 : Nat.Prime 16427 := prime_of_valid (c := cert_16427) (by decide)
theorem prime_16433 : Nat.Prime 16433 := prime_of_valid (c := cert_16433) (by decide)
theorem prime_16447 : Nat.Prime 16447 := prime_of_valid (c := cert_16447) (by decide)
theorem prime_16451 : Nat.Prime 16451 := prime_of_valid (c := cert_16451) (by decide)
theorem prime_16453 : Nat.Prime 16453 := prime_of_valid (c := cert_16453) (by decide)
theorem prime_16477 : Nat.Prime 16477 := prime_of_valid (c := cert_16477) (by decide)
theorem prime_16481 : Nat.Prime 16481 := prime_of_valid (c := cert_16481) (by decide)
theorem prime_16487 : Nat.Prime 16487 := prime_of_valid (c := cert_16487) (by decide)
theorem prime_16493 : Nat.Prime 16493 := prime_of_valid (c := cert_16493) (by decide)
theorem prime_16519 : Nat.Prime 16519 := prime_of_valid (c := cert_16519) (by decide)
theorem prime_16529 : Nat.Prime 16529 := prime_of_valid (c := cert_16529) (by decide)
theorem prime_16547 : Nat.Prime 16547 := prime_of_valid (c := cert_16547) (by decide)
theorem prime_16553 : Nat.Prime 16553 := prime_of_valid (c := cert_16553) (by decide)
theorem prime_16561 : Nat.Prime 16561 := prime_of_valid (c := cert_16561) (by decide)
theorem prime_16567 : Nat.Prime 16567 := prime_of_valid (c := cert_16567) (by decide)
theorem prime_16573 : Nat.Prime 16573 := prime_of_valid (c := cert_16573) (by decide)
theorem prime_16603 : Nat.Prime 16603 := prime_of_valid (c := cert_16603) (by decide)
theorem prime_16607 : Nat.Prime 16607 := prime_of_valid (c := cert_16607) (by decide)
theorem prime_16619 : Nat.Prime 16619 := prime_of_valid (c := cert_16619) (by decide)
theorem prime_16631 : Nat.Prime 16631 := prime_of_valid (c := cert_16631) (by decide)
theorem prime_16633 : Nat.Prime 16633 := prime_of_valid (c := cert_16633) (by decide)
theorem prime_16649 : Nat.Prime 16649 := prime_of_valid (c := cert_16649) (by decide)
theorem prime_16651 : Nat.Prime 16651 := prime_of_valid (c := cert_16651) (by decide)
theorem prime_16657 : Nat.Prime 16657 := prime_of_valid (c := cert_16657) (by decide)
theorem prime_16661 : Nat.Prime 16661 := prime_of_valid (c := cert_16661) (by decide)
theorem prime_16673 : Nat.Prime 16673 := prime_of_valid (c := cert_16673) (by decide)
theorem prime_16691 : Nat.Prime 16691 := prime_of_valid (c := cert_16691) (by decide)
theorem prime_16693 : Nat.Prime 16693 := prime_of_valid (c := cert_16693) (by decide)
theorem prime_16699 : Nat.Prime 16699 := prime_of_valid (c := cert_16699) (by decide)
theorem prime_16703 : Nat.Prime 16703 := prime_of_valid (c := cert_16703) (by decide)
theorem prime_16729 : Nat.Prime 16729 := prime_of_valid (c := cert_16729) (by decide)
theorem prime_16741 : Nat.Prime 16741 := prime_of_valid (c := cert_16741) (by decide)
theorem prime_16747 : Nat.Prime 16747 := prime_of_valid (c := cert_16747) (by decide)
theorem prime_16759 : Nat.Prime 16759 := prime_of_valid (c := cert_16759) (by decide)
theorem prime_16763 : Nat.Prime 16763 := prime_of_valid (c := cert_16763) (by decide)
theorem prime_16787 : Nat.Prime 16787 := prime_of_valid (c := cert_16787) (by decide)
theorem prime_16811 : Nat.Prime 16811 := prime_of_valid (c := cert_16811) (by decide)
theorem prime_16823 : Nat.Prime 16823 := prime_of_valid (c := cert_16823) (by decide)
theorem prime_16829 : Nat.Prime 16829 := prime_of_valid (c := cert_16829) (by decide)
theorem prime_16831 : Nat.Prime 16831 := prime_of_valid (c := cert_16831) (by decide)
theorem prime_16843 : Nat.Prime 16843 := prime_of_valid (c := cert_16843) (by decide)
theorem prime_16871 : Nat.Prime 16871 := prime_of_valid (c := cert_16871) (by decide)
theorem prime_16879 : Nat.Prime 16879 := prime_of_valid (c := cert_16879) (by decide)
theorem prime_16883 : Nat.Prime 16883 := prime_of_valid (c := cert_16883) (by decide)
theorem prime_16889 : Nat.Prime 16889 := prime_of_valid (c := cert_16889) (by decide)
theorem prime_16901 : Nat.Prime 16901 := prime_of_valid (c := cert_16901) (by decide)
theorem prime_16903 : Nat.Prime 16903 := prime_of_valid (c := cert_16903) (by decide)
theorem prime_16921 : Nat.Prime 16921 := prime_of_valid (c := cert_16921) (by decide)
theorem prime_16927 : Nat.Prime 16927 := prime_of_valid (c := cert_16927) (by decide)
theorem prime_16931 : Nat.Prime 16931 := prime_of_valid (c := cert_16931) (by decide)
theorem prime_16937 : Nat.Prime 16937 := prime_of_valid (c := cert_16937) (by decide)
theorem prime_16943 : Nat.Prime 16943 := prime_of_valid (c := cert_16943) (by decide)
theorem prime_16963 : Nat.Prime 16963 := prime_of_valid (c := cert_16963) (by decide)
theorem prime_16979 : Nat.Prime 16979 := prime_of_valid (c := cert_16979) (by decide)
theorem prime_16981 : Nat.Prime 16981 := prime_of_valid (c := cert_16981) (by decide)
theorem prime_16987 : Nat.Prime 16987 := prime_of_valid (c := cert_16987) (by decide)
theorem prime_16993 : Nat.Prime 16993 := prime_of_valid (c := cert_16993) (by decide)
theorem prime_17011 : Nat.Prime 17011 := prime_of_valid (c := cert_17011) (by decide)
theorem prime_17021 : Nat.Prime 17021 := prime_of_valid (c := cert_17021) (by decide)
theorem prime_17027 : Nat.Prime 17027 := prime_of_valid (c := cert_17027) (by decide)
theorem prime_17029 : Nat.Prime 17029 := prime_of_valid (c := cert_17029) (by decide)
theorem prime_17033 : Nat.Prime 17033 := prime_of_valid (c := cert_17033) (by decide)
theorem prime_17041 : Nat.Prime 17041 := prime_of_valid (c := cert_17041) (by decide)
theorem prime_17047 : Nat.Prime 17047 := prime_of_valid (c := cert_17047) (by decide)
theorem prime_17053 : Nat.Prime 17053 := prime_of_valid (c := cert_17053) (by decide)
theorem prime_17077 : Nat.Prime 17077 := prime_of_valid (c := cert_17077) (by decide)
theorem prime_17093 : Nat.Prime 17093 := prime_of_valid (c := cert_17093) (by decide)
theorem prime_17099 : Nat.Prime 17099 := prime_of_valid (c := cert_17099) (by decide)
theorem prime_17107 : Nat.Prime 17107 := prime_of_valid (c := cert_17107) (by decide)
theorem prime_17117 : Nat.Prime 17117 := prime_of_valid (c := cert_17117) (by decide)
theorem prime_17123 : Nat.Prime 17123 := prime_of_valid (c := cert_17123) (by decide)
theorem prime_17137 : Nat.Prime 17137 := prime_of_valid (c := cert_17137) (by decide)
theorem prime_17159 : Nat.Prime 17159 := prime_of_valid (c := cert_17159) (by decide)
theorem prime_17167 : Nat.Prime 17167 := prime_of_valid (c := cert_17167) (by decide)
theorem prime_17183 : Nat.Prime 17183 := prime_of_valid (c := cert_17183) (by decide)
theorem prime_17189 : Nat.Prime 17189 := prime_of_valid (c := cert_17189) (by decide)
theorem prime_17191 : Nat.Prime 17191 := prime_of_valid (c := cert_17191) (by decide)
theorem prime_17203 : Nat.Prime 17203 := prime_of_valid (c := cert_17203) (by decide)
theorem prime_17207 : Nat.Prime 17207 := prime_of_valid (c := cert_17207) (by decide)
theorem prime_17209 : Nat.Prime 17209 := prime_of_valid (c := cert_17209) (by decide)
theorem prime_17231 : Nat.Prime 17231 := prime_of_valid (c := cert_17231) (by decide)
theorem prime_17239 : Nat.Prime 17239 := prime_of_valid (c := cert_17239) (by decide)
theorem prime_17257 : Nat.Prime 17257 := prime_of_valid (c := cert_17257) (by decide)
theorem prime_17291 : Nat.Prime 17291 := prime_of_valid (c := cert_17291) (by decide)
theorem prime_17293 : Nat.Prime 17293 := prime_of_valid (c := cert_17293) (by decide)
theorem prime_17299 : Nat.Prime 17299 := prime_of_valid (c := cert_17299) (by decide)
theorem prime_17317 : Nat.Prime 17317 := prime_of_valid (c := cert_17317) (by decide)
theorem prime_17321 : Nat.Prime 17321 := prime_of_valid (c := cert_17321) (by decide)
theorem prime_17327 : Nat.Prime 17327 := prime_of_valid (c := cert_17327) (by decide)
theorem prime_17333 : Nat.Prime 17333 := prime_of_valid (c := cert_17333) (by decide)
theorem prime_17341 : Nat.Prime 17341 := prime_of_valid (c := cert_17341) (by decide)
theorem prime_17351 : Nat.Prime 17351 := prime_of_valid (c := cert_17351) (by decide)
theorem prime_17359 : Nat.Prime 17359 := prime_of_valid (c := cert_17359) (by decide)
theorem prime_17377 : Nat.Prime 17377 := prime_of_valid (c := cert_17377) (by decide)
theorem prime_17383 : Nat.Prime 17383 := prime_of_valid (c := cert_17383) (by decide)
theorem prime_17387 : Nat.Prime 17387 := prime_of_valid (c := cert_17387) (by decide)
theorem prime_17389 : Nat.Prime 17389 := prime_of_valid (c := cert_17389) (by decide)

#print axioms Elkies28.PrattData.prime_17389

end Elkies28.PrattData
