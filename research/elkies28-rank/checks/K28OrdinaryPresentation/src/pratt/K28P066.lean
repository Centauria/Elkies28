import PrattCompact
import pratt.K28P000
import pratt.K28P001
import pratt.K28P002
import pratt.K28P006
import pratt.K28P007
import pratt.K28P010
import pratt.K28P036

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.PrattData
open Elkies28.PrattCompact

def cert_1202347 : Cert := ⟨1202347, 2, [(2, 1, cert_2), (3, 2, cert_3), (66797, 1, cert_66797)]⟩
def cert_1202363 : Cert := ⟨1202363, 5, [(2, 1, cert_2), (7, 2, cert_7), (12269, 1, cert_12269)]⟩
def cert_1202387 : Cert := ⟨1202387, 2, [(2, 1, cert_2), (601193, 1, cert_601193)]⟩
def cert_1202429 : Cert := ⟨1202429, 2, [(2, 2, cert_2), (31, 1, cert_31), (9697, 1, cert_9697)]⟩
def cert_1202437 : Cert := ⟨1202437, 2, [(2, 2, cert_2), (3, 2, cert_3), (127, 1, cert_127), (263, 1, cert_263)]⟩
def cert_1202447 : Cert := ⟨1202447, 5, [(2, 1, cert_2), (7, 1, cert_7), (85889, 1, cert_85889)]⟩
def cert_1202471 : Cert := ⟨1202471, 7, [(2, 1, cert_2), (5, 1, cert_5), (120247, 1, cert_120247)]⟩
def cert_1202473 : Cert := ⟨1202473, 5, [(2, 3, cert_2), (3, 3, cert_3), (19, 1, cert_19), (293, 1, cert_293)]⟩
def cert_1202477 : Cert := ⟨1202477, 2, [(2, 2, cert_2), (11, 1, cert_11), (27329, 1, cert_27329)]⟩
def cert_1202483 : Cert := ⟨1202483, 2, [(2, 1, cert_2), (601241, 1, cert_601241)]⟩
def cert_1202497 : Cert := ⟨1202497, 5, [(2, 6, cert_2), (3, 1, cert_3), (6263, 1, cert_6263)]⟩
def cert_1202501 : Cert := ⟨1202501, 2, [(2, 2, cert_2), (5, 4, cert_5), (13, 1, cert_13), (37, 1, cert_37)]⟩
def cert_1202507 : Cert := ⟨1202507, 2, [(2, 1, cert_2), (101, 1, cert_101), (5953, 1, cert_5953)]⟩
def cert_1202561 : Cert := ⟨1202561, 7, [(2, 7, cert_2), (5, 1, cert_5), (1879, 1, cert_1879)]⟩
def cert_1202569 : Cert := ⟨1202569, 17, [(2, 3, cert_2), (3, 1, cert_3), (89, 1, cert_89), (563, 1, cert_563)]⟩
def cert_1202603 : Cert := ⟨1202603, 2, [(2, 1, cert_2), (73, 1, cert_73), (8237, 1, cert_8237)]⟩
def cert_1202629 : Cert := ⟨1202629, 10, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (103, 1, cert_103), (139, 1, cert_139)]⟩
theorem prime_1202347 : Nat.Prime 1202347 := prime_of_valid (c := cert_1202347) (by decide)
theorem prime_1202363 : Nat.Prime 1202363 := prime_of_valid (c := cert_1202363) (by decide)
theorem prime_1202387 : Nat.Prime 1202387 := prime_of_valid (c := cert_1202387) (by decide)
theorem prime_1202429 : Nat.Prime 1202429 := prime_of_valid (c := cert_1202429) (by decide)
theorem prime_1202437 : Nat.Prime 1202437 := prime_of_valid (c := cert_1202437) (by decide)
theorem prime_1202447 : Nat.Prime 1202447 := prime_of_valid (c := cert_1202447) (by decide)
theorem prime_1202471 : Nat.Prime 1202471 := prime_of_valid (c := cert_1202471) (by decide)
theorem prime_1202473 : Nat.Prime 1202473 := prime_of_valid (c := cert_1202473) (by decide)
theorem prime_1202477 : Nat.Prime 1202477 := prime_of_valid (c := cert_1202477) (by decide)
theorem prime_1202483 : Nat.Prime 1202483 := prime_of_valid (c := cert_1202483) (by decide)
theorem prime_1202497 : Nat.Prime 1202497 := prime_of_valid (c := cert_1202497) (by decide)
theorem prime_1202501 : Nat.Prime 1202501 := prime_of_valid (c := cert_1202501) (by decide)
theorem prime_1202507 : Nat.Prime 1202507 := prime_of_valid (c := cert_1202507) (by decide)
theorem prime_1202561 : Nat.Prime 1202561 := prime_of_valid (c := cert_1202561) (by decide)
theorem prime_1202569 : Nat.Prime 1202569 := prime_of_valid (c := cert_1202569) (by decide)
theorem prime_1202603 : Nat.Prime 1202603 := prime_of_valid (c := cert_1202603) (by decide)
theorem prime_1202629 : Nat.Prime 1202629 := prime_of_valid (c := cert_1202629) (by decide)

#print axioms Elkies28.PrattData.prime_1202629

end Elkies28.PrattData
