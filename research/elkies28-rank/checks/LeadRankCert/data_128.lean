import Mathlib
import LeadRankCert

/-! # Real certificate of size 128 from the KSW payload.

The supports below are the literal rows (given by their nonzero column lists)
of `checks/FullMatrix/data/RelationReduced.csr`, selected one per distinct least
column.  `cert_rows.txt` records the source row index of each entry, and
`extract_cert.py` refuses to run unless the payload sha256 is
`d41a44d0126b8b49b4cd8affad9481678c4ce9086adb52f266b424bd523c94f2`. -/

namespace Elkies28.LeadRankCert.Payload

def certData : List (List ℕ) :=
  [[0, 5, 6, 9, 13, 121, 331, 928, 933, 1090, 1917, 2779, 10643, 22557, 24269, 32632, 46750],
   [1, 4, 6, 9, 13, 34, 68, 70, 1146, 2887, 2898, 3440, 7785, 31292, 49631, 62554, 62711],
   [2, 9, 13, 24, 96, 111, 1496, 2207, 5208, 15437, 15931, 18813, 25008, 27183, 68441],
   [3, 9, 13, 16, 23, 56, 186, 441, 708, 817, 14499, 16985, 29583, 35427, 41761, 70608],
   [4, 6, 9, 13, 19, 24, 60, 131, 170, 326, 337, 523, 704, 743, 1614, 4455, 10860, 16025, 25010],
   [5, 6, 9, 11, 13, 14, 107, 139, 1711, 3663, 3757, 4501, 8509, 11097, 20242, 26620, 56436],
   [6, 9, 13, 18, 68, 74, 108, 161, 234, 1758, 2956, 10560, 10782, 14080, 22457, 30822],
   [9, 13, 14, 75, 102, 217, 230, 312, 925, 4342, 10478, 25134, 38634, 55302, 76259],
   [12],
   [13],
   [17, 18, 19],
   [22, 23, 24],
   [31, 32, 33],
   [35, 36, 37],
   [38, 39, 40],
   [48, 49, 50],
   [54, 55, 56],
   [59, 60, 61],
   [62, 63, 64],
   [71, 72, 73],
   [74, 75, 76],
   [79, 80, 81],
   [85, 86, 87],
   [90, 91, 92],
   [102, 103, 104],
   [105, 106, 107],
   [108, 109, 110],
   [113, 114, 115],
   [121, 122, 123],
   [124, 125, 126],
   [127, 128, 129],
   [131, 132, 133],
   [136, 137, 138],
   [146, 147, 148],
   [149, 150, 151],
   [153, 154, 155],
   [157, 158, 159],
   [168, 169, 170],
   [174, 175, 176],
   [177, 178, 179],
   [180, 181, 182],
   [185, 186, 187],
   [189, 190, 191],
   [192, 193, 194],
   [196, 197, 198],
   [202, 203, 204],
   [213, 214, 215],
   [218, 219, 220],
   [221, 222, 223],
   [226, 227, 228],
   [230, 231, 232],
   [233, 234, 235],
   [237, 238, 239],
   [250, 251, 252],
   [262, 263, 264],
   [266, 267, 268],
   [269, 270, 271],
   [274, 275, 276],
   [283, 284, 285],
   [286, 287, 288],
   [295, 296, 297],
   [301, 302, 303],
   [307, 308, 309],
   [318, 319, 320],
   [324, 325, 326],
   [340, 341, 342],
   [343, 344, 345],
   [350, 351, 352],
   [353, 354, 355],
   [356, 357, 358],
   [370, 371, 372],
   [374, 375, 376],
   [379, 380, 381],
   [384, 385, 386],
   [389, 390, 391],
   [392, 393, 394],
   [400, 401, 402],
   [405, 406, 407],
   [408, 409, 410],
   [414, 415, 416],
   [418, 419, 420],
   [425, 426, 427],
   [431, 432, 433],
   [440, 441, 442],
   [445, 446, 447],
   [448, 449, 450],
   [456, 457, 458],
   [462, 463, 464],
   [472, 473, 474],
   [488, 489, 490],
   [492, 493, 494],
   [496, 497, 498],
   [499, 500, 501],
   [504, 505, 506],
   [513, 514, 515],
   [516, 517, 518],
   [519, 520, 521],
   [528, 529, 530],
   [533, 534, 535],
   [537, 538, 539],
   [545, 546, 547],
   [556, 557, 558],
   [563, 564, 565],
   [568, 569, 570],
   [578, 579, 580],
   [588, 589, 590],
   [593, 594, 595],
   [598, 599, 600],
   [602, 603, 604],
   [605, 606, 607],
   [612, 613, 614],
   [615, 616, 617],
   [620, 621, 622],
   [627, 628, 629],
   [636, 637, 638],
   [645, 646, 647],
   [653, 654, 655],
   [660, 661, 662],
   [670, 671, 672],
   [678, 679, 680],
   [688, 689, 690],
   [691, 692, 693],
   [699, 700, 701],
   [704, 705, 706],
   [711, 712, 713],
   [718, 719, 720],
   [724, 725, 726],
   [727, 728, 729]]

set_option maxRecDepth 1000000 in
theorem certData_length : certData.length = 128 := by decide

set_option maxRecDepth 1000000 in
theorem hne : ∀ i : Fin certData.length, certData.get i ≠ [] := by decide

set_option maxRecDepth 1000000 in
theorem hmin : ∀ i : Fin certData.length, ∀ c ∈ certData.get i, (certData.get i).headD 0 ≤ c := by decide

set_option maxRecDepth 1000000 in
theorem hinj : ∀ i j : Fin certData.length, (certData.get i).headD 0 = (certData.get j).headD 0 → i = j := by decide

set_option maxRecDepth 1000000 in
theorem hbdd : ∀ i : Fin certData.length, (certData.get i).headD 0 < 92638 := by decide

def certRow : Fin certData.length → Fin 92638 → ZMod 2 :=
  fun i j => if j.val ∈ certData.get i then 1 else 0

theorem certRow_independent : LinearIndependent (ZMod 2) certRow :=
  linearIndependent_of_supports certData hne hmin hinj hbdd (ZMod 2)

/-- Transport: any matrix whose rows contain these rows has rank at least
128. -/
theorem payload_rank_ge (m : ℕ) (M : Matrix (Fin m) (Fin 92638) (ZMod 2))
    (ρ : Fin certData.length → Fin m) (hM : ∀ i, M.row (ρ i) = certRow i) :
    128 ≤ M.rank := by
  have hLI : LinearIndependent (ZMod 2) (fun i => M.row (ρ i)) := by
    rw [show (fun i => M.row (ρ i)) = certRow from funext hM]
    exact certRow_independent
  have h2 : certData.length ≤ M.rank := le_rank_of_independent_rows M ρ hLI
  simpa [certData_length] using h2

end Elkies28.LeadRankCert.Payload
