import K28ActualTwoTorsionShort
import K28OrdinaryPresentation
import roots.K28R000
import K28ZModBinaryPower
import K28Audit.AxiomCheck

/-!
# Quadratic characters at actual retained K28 primes

These 22 degree-one primes are literal retained columns, not a new factor base.
The matrix on the actual `shortZ` family and a left inverse are kernel checked.
This is the retained-character input; it does not assert class-group rank 22,
all ordinary rows, ordinary generation, or an integer-kernel equality.
-/
open NumberField Matrix IsDedekindDomain UniqueFactorizationMonoid
open K28Cubic (K)
open scoped BigOperators nonZeroDivisors

namespace Elkies28.K28RetainedQuadratic

open K28IntegralTriple K28ShortCharacterRank K28ClassTwoTorsionBridge
open K28ActualTwoTorsionShort K28RootDatum K28ZModBinaryPower
open K28OrdinaryPresentation
open K28Cubic (k c1)
open K28EtaGenerator (xiD)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

noncomputable section

/-- Zero-based original raw-column labels. -/
def retainedRaw : Fin 22 → Fin 92945 :=
  ![18, 19, 29, 39, 40, 42, 44, 45, 46, 47, 52, 57, 60, 61, 65, 69, 71, 72, 77, 80, 84, 85]

/-- Their retained ordinals; equality with raw labels is checked, not assumed. -/
def retainedSlot : Fin 22 → Fin 92638 :=
  ![18, 19, 29, 39, 40, 42, 44, 45, 46, 47, 52, 57, 60, 61, 65, 69, 71, 72, 77, 80, 84, 85]

/-- The actual root-labelled maximal-order primes. -/
def retainedDatum : Fin 22 → Datum :=
  ![Elkies28.K28R000.datum003, Elkies28.K28R000.datum004, Elkies28.K28R000.datum014, Elkies28.K28R000.datum024, Elkies28.K28R000.datum025, Elkies28.K28R000.datum027, Elkies28.K28R000.datum029, Elkies28.K28R000.datum030, Elkies28.K28R000.datum031, Elkies28.K28R000.datum032, Elkies28.K28R000.datum037, Elkies28.K28R000.datum042, Elkies28.K28R000.datum045, Elkies28.K28R000.datum046, Elkies28.K28R000.datum050, Elkies28.K28R000.datum054, Elkies28.K28R000.datum056, Elkies28.K28R000.datum057, Elkies28.K28R000.datum062, Elkies28.K28R000.datum065, Elkies28.K28R000.datum069, Elkies28.K28R000.datum070]

/-- The residue of the actual integral generator eta. -/
def retainedEta : Fin 22 → Nat :=
  ![39, 28, 21, 100, 107, 135, 107, 74, 36, 174, 63, 82, 167, 195, 116, 313, 217, 182, 102, 33, 377, 106]

/-- Quadratic-residue signs, with one bit for each actual shortZ. -/
def retainedMatrix : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  ![![1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1],
  ![1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1],
  ![0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0],
  ![0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1],
  ![1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0],
  ![1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
  ![0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1],
  ![1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1],
  ![0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1],
  ![0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0],
  ![0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0],
  ![0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0],
  ![0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0],
  ![1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1],
  ![1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1],
  ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0],
  ![1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
  ![1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0],
  ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1],
  ![1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0],
  ![1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0],
  ![1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0]]

/-- A left inverse over F2. -/
def retainedInverse : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  ![![0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1],
  ![0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1],
  ![1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0],
  ![0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0],
  ![1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1],
  ![1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1],
  ![0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0],
  ![0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
  ![0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1],
  ![1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1],
  ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1],
  ![1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0],
  ![1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1],
  ![0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0],
  ![0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0],
  ![1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0],
  ![0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1],
  ![0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1]]

theorem retained_keep (j : Fin 22) :
    (FullData.keep (retainedSlot j)).val = (retainedRaw j).val := by
  fin_cases j <;> decide +kernel

theorem retained_rawPrime (j : Fin 22) :
    rawPrime (retainedRaw j) = (retainedDatum j).primeIdeal := by
  fin_cases j <;> rfl

theorem retained_ordinaryPrime (j : Fin 22) :
    ordinaryPrime (retainedSlot j) = (retainedDatum j).primeIdeal := by
  unfold ordinaryPrime
  rw [show FullData.keep (retainedSlot j) = retainedRaw j from Fin.ext (retained_keep j)]
  exact retained_rawPrime j

theorem retained_ordinaryClass (j : Fin 22) :
    ordinaryClass (retainedSlot j) =
      Additive.ofMul (retainedDatum j).primeIdeal.classGroupMk := by
  rw [ordinaryClass, retained_ordinaryPrime]

theorem retained_eta_coordinate (j : Fin 22) :
    (c1 : ZMod (retainedDatum j).rationalPrime) *
      (retainedEta j : ZMod (retainedDatum j).rationalPrime) =
      ((retainedDatum j).translatedRoot : ZMod (retainedDatum j).rationalPrime) ^ 2 -
        (k : ZMod (retainedDatum j).rationalPrime) *
          ((retainedDatum j).translatedRoot : ZMod (retainedDatum j).rationalPrime) -
        2 * (xiD : ZMod (retainedDatum j).rationalPrime) := by
  fin_cases j <;> decide

private theorem residue_nonzero_0 (i : Fin 22) :
    (retainedDatum 0).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 0) (retainedEta 0) (retained_eta_coordinate 0)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum003] <;> decide

private theorem character_row_0 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 0).rationalPrime)
      ((retainedDatum 0).residueMap (eval (shortZ i))) =
        if retainedMatrix 0 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 0) (retainedEta 0) (retained_eta_coordinate 0)]
  fin_cases i
  · change quadraticChar (ZMod 41) (163672461312259166643125242224098537702560675877993068827 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125242224098537702560675877993068827 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (221707153455362787238272554794684909833628495549701648027 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272554794684909833628495549701648027 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (278295657829462167818818501464724712720908873987347112587 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818501464724712720908873987347112587 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (469970294355824300514691994564966978515719398552833800027 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514691994564966978515719398552833800027 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (330496240279598846442185096834445336682041754072575579027 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185096834445336682041754072575579027 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (1085278811751717849810933664039746874882221486391158528027 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933664039746874882221486391158528027 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (3499654032767706191871649366134171290059615735647785608524892064712016675125690524307 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649366134171290059615735647785608524892064712016675125690524307 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (3658389130608174847961514366302389190549364100468962753810991253480715184982052577107 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514366302389190549364100468962753810991253480715184982052577107 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (5119053051731271487692044968017365846323768801533962107236964677844848556395306397107 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692044968017365846323768801533962107236964677844848556395306397107 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (3237439654082724362503600483010292245697590200583919596656117114518155405894374969107 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600483010292245697590200583919596656117114518155405894374969107 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (8821411118758186716126446006267362939458859100374524281559216328117894703781166050387 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446006267362939458859100374524281559216328117894703781166050387 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (10296409048553221800776525495384452106522585197358070986257925492412651075737439643347 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525495384452106522585197358070986257925492412651075737439643347 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (4399691944099928122720726996021238330448740740686801785328708409300943092169350145907 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720726996021238330448740740686801785328708409300943092169350145907 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (4521707740909404450060452897357756913356182078661889248875054445617800196936106220747 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060452897357756913356182078661889248875054445617800196936106220747 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (4232226994967031463737981110757139072303516090654092440273927534298150162257944090707 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981110757139072303516090654092440273927534298150162257944090707 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (9081081768579095287016795515372858160090047917197705276492385684811247696746964598507 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795515372858160090047917197705276492385684811247696746964598507 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (6811075745522117256335675856873054068000590456094543712800188528290196217692478577747 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335675856873054068000590456094543712800188528290196217692478577747 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (3044406815247572311245084229159349804051552026946392278957285120240432705652231887147 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084229159349804051552026946392278957285120240432705652231887147 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (9715242977131787389572118669842602587017635361244770895560777170990820523937612375307 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118669842602587017635361244770895560777170990820523937612375307 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (7165259507757065389910387175944656542197620852516680876510824463678896536284066793107 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387175944656542197620852516680876510824463678896536284066793107 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (7625793126387131354579805300059034992250282546931408574610887340110161795246601326827 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805300059034992250282546931408574610887340110161795246601326827 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (13045633086201298870154988413641566539165470838539901437157485495001377023861765044307 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988413641566539165470838539901437157485495001377023861765044307 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_1 (i : Fin 22) :
    (retainedDatum 1).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 1) (retainedEta 1) (retained_eta_coordinate 1)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum004] <;> decide

private theorem character_row_1 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 1).rationalPrime)
      ((retainedDatum 1).residueMap (eval (shortZ i))) =
        if retainedMatrix 1 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 1) (retainedEta 1) (retained_eta_coordinate 1)]
  fin_cases i
  · change quadraticChar (ZMod 41) (163672461312259166643125242574497478233482984564135841134 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125242574497478233482984564135841134 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (221707153455362787238272555272442169028569697046431847534 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272555272442169028569697046431847534 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (278295657829462167818818502181352199310923236377458031054 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818502181352199310923236377458031054 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (469970294355824300514691995745205204654903035190526231534 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514691995745205204654903035190526231534 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (330496240279598846442185097698185823711439559266262389534 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185097698185823711439559266262389534 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (1085278811751717849810933666779478929481249931990831047534 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933666779478929481249931990831047534 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (3499654032767706191871649375122614638534321440015276046043867764107765038244528747294 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649375122614638534321440015276046043867764107765038244528747294 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (3658389130608174847961514375754558212869018633491471381620810995985812918898127284894 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514375754558212869018633491471381620810995985812918898127284894 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (5119053051731271487692044981150529391449330210665931388417519267947887631612749964894 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692044981150529391449330210665931388417519267947887631612749964894 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (3237439654082724362503600491680142970920196359497430048634818012881886460287524388894 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600491680142970920196359497430048634818012881886460287524388894 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (8821411118758186716126446029287712464098090537957016328110577859044446761497031658654 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446029287712464098090537957016328110577859044446761497031658654 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (10296409048553221800776525522248078813294440132918650486799514800223740797191564354974 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525522248078813294440132918650486799514800223740797191564354974 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (4399691944099928122720727007463001570391532491302108006621829070915519781887057174494 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727007463001570391532491302108006621829070915519781887057174494 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (4521707740909404450060452909146931481027811388193744972904297352107606132119869085774 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060452909146931481027811388193744972904297352107606132119869085774 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (4232226994967031463737981121758900865504767322280011195573258716464728646368235816094 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981121758900865504767322280011195573258716464728646368235816094 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (9081081768579095287016795539059647553305339467692691446090590883649872465833083703694 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795539059647553305339467692691446090590883649872465833083703694 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (6811075745522117256335675874761033815441482534228441953023935315406489048254106479774 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335675874761033815441482534228441953023935315406489048254106479774 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (3044406815247572311245084237044706901762764602330096323404671218853823052616444354574 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084237044706901762764602330096323404671218853823052616444354574 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (9715242977131787389572118695187563829751486987930839727338871195056558915569457689294 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118695187563829751486987930839727338871195056558915569457689294 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (7165259507757065389910387194719719448031809272442984824525970499993295203644599556894 : ZMod 41) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387194719719448031809272442984824525970499993295203644599556894 : ZMod 41) (1 : ZMod 41)
      [false, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (7625793126387131354579805319992288508190828290272347733554772083288040154234940917134 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805319992288508190828290272347733554772083288040154234940917134 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 41) (13045633086201298870154988447760298351276383534838461082230095605223797936698858587294 : ZMod 41) = -1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988447760298351276383534838461082230095605223797936698858587294 : ZMod 41) (40 : ZMod 41)
      [false, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_2 (i : Fin 22) :
    (retainedDatum 2).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 2) (retainedEta 2) (retained_eta_coordinate 2)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum014] <;> decide

private theorem character_row_2 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 2).rationalPrime)
      ((retainedDatum 2).residueMap (eval (shortZ i))) =
        if retainedMatrix 2 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 2) (retainedEta 2) (retained_eta_coordinate 2)]
  fin_cases i
  · change quadraticChar (ZMod 101) (163672461312259166643125245027290061949979479937251087283 : ZMod 101) = 1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125245027290061949979479937251087283 : ZMod 101) (1 : ZMod 101)
      [false, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (221707153455362787238272558616742983393198442093659084083 : ZMod 101) = -1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272558616742983393198442093659084083 : ZMod 101) (100 : ZMod 101)
      [false, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (278295657829462167818818507197744605441064107678350300323 : ZMod 101) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818507197744605441064107678350300323 : ZMod 101) (1 : ZMod 101)
      [false, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (469970294355824300514692004006872787629228826224489092083 : ZMod 101) = 1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692004006872787629228826224489092083 : ZMod 101) (1 : ZMod 101)
      [false, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (330496240279598846442185103744369232917264530192185903083 : ZMod 101) = 1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185103744369232917264530192185903083 : ZMod 101) (1 : ZMod 101)
      [false, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (1085278811751717849810933685957603311674489385758654524083 : ZMod 101) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933685957603311674489385758654524083 : ZMod 101) (100 : ZMod 101)
      [false, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (3499654032767706191871649438041718077857614101717864334446417387263686500677769748203 : ZMod 101) = -1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649438041718077857614101717864334446417387263686500677769748203 : ZMod 101) (100 : ZMod 101)
      [false, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (3658389130608174847961514441919741369107006649795830276355003653166171363452055679403 : ZMod 101) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514441919741369107006649795830276355003653166171363452055679403 : ZMod 101) (1 : ZMod 101)
      [false, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (5119053051731271487692045073082674207328990792491428577273237893317265827829604379403 : ZMod 101) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045073082674207328990792491428577273237893317265827829604379403 : ZMod 101) (1 : ZMod 101)
      [false, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (3237439654082724362503600552369098047478724512453161501470724996240374497944559767403 : ZMod 101) = -1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600552369098047478724512453161501470724996240374497944559767403 : ZMod 101) (100 : ZMod 101)
      [false, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (8821411118758186716126446190430159136573814308605171156624079428807586248942257956523 : ZMod 101) = 1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446190430159136573814308605171156624079428807586248942257956523 : ZMod 101) (1 : ZMod 101)
      [false, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (10296409048553221800776525710293465760698720642790648986714359138793911402673327576363 : ZMod 101) = -1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525710293465760698720642790648986714359138793911402673327576363 : ZMod 101) (100 : ZMod 101)
      [false, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (4399691944099928122720727087555344249991612785945642520634352425883111353773051814603 : ZMod 101) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727087555344249991612785945642520634352425883111353773051814603 : ZMod 101) (100 : ZMod 101)
      [false, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (4521707740909404450060452991671153454729789813861080449954339396337899140635947380963 : ZMod 101) = -1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060452991671153454729789813861080449954339396337899140635947380963 : ZMod 101) (100 : ZMod 101)
      [false, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (4232226994967031463737981198771233417914017190384630119739183928845936100099539333803 : ZMod 101) = -1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981198771233417914017190384630119739183928845936100099539333803 : ZMod 101) (100 : ZMod 101)
      [false, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (9081081768579095287016795704867173305813521214758957054960116541714931403744554880003 : ZMod 101) = 1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795704867173305813521214758957054960116541714931403744554880003 : ZMod 101) (1 : ZMod 101)
      [false, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (6811075745522117256335675999976892047528539215791215144323142561927424639158280033963 : ZMod 101) = -1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335675999976892047528539215791215144323142561927424639158280033963 : ZMod 101) (100 : ZMod 101)
      [false, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (3044406815247572311245084292242206585741607482707226635266158563084606702491797866563 : ZMod 101) = -1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084292242206585741607482707226635266158563084606702491797866563 : ZMod 101) (100 : ZMod 101)
      [false, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (9715242977131787389572118872602292528889670518793517517908328049844886115973268327203 : ZMod 101) = 1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118872602292528889670518793517517908328049844886115973268327203 : ZMod 101) (1 : ZMod 101)
      [false, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (7165259507757065389910387326145159788871994883911392016829271135122811546282854343403 : ZMod 101) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387326145159788871994883911392016829271135122811546282854343403 : ZMod 101) (1 : ZMod 101)
      [false, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (7625793126387131354579805459525063119775585715695035219222942628205949992073257889283 : ZMod 101) = -1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805459525063119775585715695035219222942628205949992073257889283 : ZMod 101) (100 : ZMod 101)
      [false, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 101) (13045633086201298870154988686591421036054434801132857863107201062494604245303886828203 : ZMod 101) = 1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988686591421036054434801132857863107201062494604245303886828203 : ZMod 101) (1 : ZMod 101)
      [false, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_3 (i : Fin 22) :
    (retainedDatum 3).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 3) (retainedEta 3) (retained_eta_coordinate 3)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum024] <;> decide

private theorem character_row_3 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 3).rationalPrime)
      ((retainedDatum 3).residueMap (eval (shortZ i))) =
        if retainedMatrix 3 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 137) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 3) (retainedEta 3) (retained_eta_coordinate 3)]
  fin_cases i
  · change quadraticChar (ZMod 137) (163672461312259166643125243119562496837191255735013334056 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125243119562496837191255735013334056 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (221707153455362787238272556015620127776307357033778671656 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272556015620127776307357033778671656 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (278295657829462167818818503296106067339885813310063751336 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818503296106067339885813310063751336 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (469970294355824300514691997581131334204795594286036527656 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514691997581131334204795594286036527656 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (330496240279598846442185099041782136868331936115541719656 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185099041782136868331936115541719656 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (1085278811751717849810933671041284347746456638360532591656 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933671041284347746456638360532591656 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (3499654032767706191871649389104637625050979345803411156894520790728639797258438203496 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649389104637625050979345803411156894520790728639797258438203496 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (3658389130608174847961514390457932247588998447856218766233696431366804305509492961896 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514390457932247588998447856218766233696431366804305509492961896 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (5119053051731271487692045001579894906090022618136571224086719850501472137657644801896 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045001579894906090022618136571224086719850501472137657644801896 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (3237439654082724362503600505166577432377946578966143049754020294843755825594013217896 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600505166577432377946578966143049754020294843755825594013217896 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (8821411118758186716126446065097145057982744478119797326124576152118090624156952709736 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446065097145057982744478119797326124576152118090624156952709736 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (10296409048553221800776525564035942579385642033759313012866150208377212315251818624616 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525564035942579385642033759313012866150208377212315251818624616 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (4399691944099928122720727025261299943636560148370021737995991903871170671570729128296 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727025261299943636560148370021737995991903871170671570729128296 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (4521707740909404450060452927485647475184408970756576127575126067661470083212468571816 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060452927485647475184408970756576127575126067661470083212468571816 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (4232226994967031463737981138872752543818450158574291933865276688162829729741908142696 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981138872752543818450158574291933865276688162829729741908142696 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (9081081768579095287016795575905764387197245366348848761003728481030809113864709021096 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795575905764387197245366348848761003728481030809113864709021096 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (6811075745522117256335675902586780089239459627150441404174921982411075345210556467816 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335675902586780089239459627150441404174921982411075345210556467816 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (3044406815247572311245084249310817942647324786035451828394711963454835146851163311016 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084249310817942647324786035451828394711963454835146851163311016 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (9715242977131787389572118734613059096227923104896910555238897687151172737635941731496 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118734613059096227923104896910555238897687151172737635941731496 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (7165259507757065389910387223925372857108316768409921448534002844585277238957570209896 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387223925372857108316768409921448534002844585277238957570209896 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (7625793126387131354579805350999571755210648100664543449364154427951334399305360838056 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805350999571755210648100664543449364154427951334399305360838056 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (13045633086201298870154988500833881170117697314077478261590354852780128332594320763496 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988500833881170117697314077478261590354852780128332594320763496 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_4 (i : Fin 22) :
    (retainedDatum 4).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 4) (retainedEta 4) (retained_eta_coordinate 4)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum025] <;> decide

private theorem character_row_4 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 4).rationalPrime)
      ((retainedDatum 4).residueMap (eval (shortZ i))) =
        if retainedMatrix 4 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 137) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 4) (retainedEta 4) (retained_eta_coordinate 4)]
  fin_cases i
  · change quadraticChar (ZMod 137) (163672461312259166643125246935017627062862778483333320510 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125246935017627062862778483333320510 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (221707153455362787238272561217865839010184601497383976510 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272561217865839010184601497383976510 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (278295657829462167818818511099383143542337476390481329310 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818511099383143542337476390481329310 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (469970294355824300514692010432614241053757132506786136510 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692010432614241053757132506786136510 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (330496240279598846442185108446956328966292198612674566510 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185108446956328966292198612674566510 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (1085278811751717849810933700873922275602617207500620936510 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933700873922275602617207500620936510 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (3499654032767706191871649486978798530665080295296254829884081912636414374086052972910 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649486978798530665080295296254829884081912636414374086052972910 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (3658389130608174847961514493381550490625972523867181108059167815556556431085074076910 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514493381550490625972523867181108059167815556556431085074076910 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (5119053051731271487692045144585453508569681373328893307569084816375020525139187636910 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045144585453508569681373328893307569084816375020525139187636910 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (3237439654082724362503600599571618662580174327262910205794931335409009718714009996910 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600599571618662580174327262910205794931335409009718714009996910 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (8821411118758186716126446315763173215167485735507219743379371145364944570393814083310 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446315763173215167485735507219743379371145364944570393814083310 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (10296409048553221800776525856550988942014854016913562522854191859814460799023077808110 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525856550988942014854016913562522854191859814460799023077808110 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (4399691944099928122720727149849388556347933661457042006394312796535288217935910180910 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727149849388556347933661457042006394312796535288217935910180910 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (4521707740909404450060453055856659434276521910191541807469001015046792359029523470110 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060453055856659434276521910191541807469001015046792359029523470110 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (4232226994967031463737981258669714292010742160899624878708093235821915052146858204910 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981258669714292010742160899624878708093235821915052146858204910 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (9081081768579095287016795833828582224432486312372276771452857872715098214494760418910 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795833828582224432486312372276771452857872715098214494760418910 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (6811075745522117256335676097367004005819533121763490443127672520824290407398980880110 : ZMod 137) = -1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676097367004005819533121763490443127672520824290407398980880110 : ZMod 137) (136 : ZMod 137)
      [false, false, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (3044406815247572311245084335173595228836726617865406158143526132708856136500545702110 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084335173595228836726617865406158143526132708856136500545702110 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (9715242977131787389572119010591525961554298700832014976867212458883544433336986602910 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572119010591525961554298700832014976867212458883544433336986602910 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (7165259507757065389910387428364946720637715869090092967589552752135199221235234156910 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387428364946720637715869090092967589552752135199221235234156910 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (7625793126387131354579805568050554484342732496953508511296891707617788707866727420510 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805568050554484342732496953508511296891707617788707866727420510 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 137) (13045633086201298870154988872348960901995090784098795732993443317106035680770404572910 : ZMod 137) = 1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988872348960901995090784098795732993443317106035680770404572910 : ZMod 137) (1 : ZMod 137)
      [false, false, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_5 (i : Fin 22) :
    (retainedDatum 5).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 5) (retainedEta 5) (retained_eta_coordinate 5)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum027] <;> decide

private theorem character_row_5 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 5).rationalPrime)
      ((retainedDatum 5).residueMap (eval (shortZ i))) =
        if retainedMatrix 5 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 157) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 5) (retainedEta 5) (retained_eta_coordinate 5)]
  fin_cases i
  · change quadraticChar (ZMod 157) (163672461312259166643125244131826102815449736505520422054 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125244131826102815449736505520422054 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (221707153455362787238272557395807765450620417034871660454 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272557395807765450620417034871660454 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (278295657829462167818818505366363250822188004780923261574 : ZMod 157) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818505366363250822188004780923261574 : ZMod 157) (1 : ZMod 157)
      [false, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (469970294355824300514692000990708431940253466916575964454 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692000990708431940253466916575964454 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (330496240279598846442185101537032432731075184574509362454 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185101537032432731075184574509362454 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (1085278811751717849810933678956065838810355070214570060454 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933678956065838810355070214570060454 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (3499654032767706191871649415071251742867132319387626850501087979711270680048455669014 : ZMod 157) = 1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649415071251742867132319387626850501087979711270680048455669014 : ZMod 157) (1 : ZMod 157)
      [false, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (3658389130608174847961514417764198312068388015275570514095934624391768010778128894614 : ZMod 157) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514417764198312068388015275570514095934624391768010778128894614 : ZMod 157) (1 : ZMod 157)
      [false, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (5119053051731271487692045039520145147564563770643100011903073957280903920804139574614 : ZMod 157) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045039520145147564563770643100011903073957280903920804139574614 : ZMod 157) (1 : ZMod 157)
      [false, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (3237439654082724362503600530212812860799080735473833770835323552945700720507395118614 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600530212812860799080735473833770835323552945700720507395118614 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (8821411118758186716126446131600377018052688199786674368693646738000578037151888897174 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446131600377018052688199786674368693646738000578037151888897174 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (10296409048553221800776525641641975287838903708759261950415432382560706551416174195094 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525641641975287838903708759261950415432382560706551416174195094 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (4399691944099928122720727058315282636805138479103399980368765740476770634026786432214 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727058315282636805138479103399980368765740476770634026786432214 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (4521707740909404450060452961543262892902996069127257093367622021298357909933930629894 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060452961543262892902996069127257093367622021298357909933930629894 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (4232226994967031463737981170655619946400311239272399718824352118019151695013728881814 : ZMod 157) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981170655619946400311239272399718824352118019151695013728881814 : ZMod 157) (1 : ZMod 157)
      [false, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (9081081768579095287016795644334267078709175999611219624653996910982083872398404057414 : ZMod 157) = 1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795644334267078709175999611219624653996910982083872398404057414 : ZMod 157) (1 : ZMod 157)
      [false, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (6811075745522117256335675954263166026291700381299031227280858449573759954072147743894 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335675954263166026291700381299031227280858449573759954072147743894 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (3044406815247572311245084272090738447146721855346172087653193354712832314107532042694 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084272090738447146721855346172087653193354712832314107532042694 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (9715242977131787389572118807831836019682438135291867778537204249504930049727172571014 : ZMod 157) = 1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118807831836019682438135291867778537204249504930049727172571014 : ZMod 157) (1 : ZMod 157)
      [false, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (7165259507757065389910387278164443473963465647978850335299288706538245021395664526614 : ZMod 157) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387278164443473963465647978850335299288706538245021395664526614 : ZMod 157) (1 : ZMod 157)
      [false, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (7625793126387131354579805408584526356817563217052183777122118897046680700314347978054 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805408584526356817563217052183777122118897046680700314347978054 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 157) (13045633086201298870154988599399106405106364306106479202096418419000502733434764709014 : ZMod 157) = -1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988599399106405106364306106479202096418419000502733434764709014 : ZMod 157) (156 : ZMod 157)
      [false, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_6 (i : Fin 22) :
    (retainedDatum 6).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 6) (retainedEta 6) (retained_eta_coordinate 6)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum029] <;> decide

private theorem character_row_6 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 6).rationalPrime)
      ((retainedDatum 6).residueMap (eval (shortZ i))) =
        if retainedMatrix 6 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 173) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 6) (retainedEta 6) (retained_eta_coordinate 6)]
  fin_cases i
  · change quadraticChar (ZMod 173) (163672461312259166643125245844887589855529210114388062666 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125245844887589855529210114388062666 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (221707153455362787238272559731509921514792255495500056266 : ZMod 173) = -1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272559731509921514792255495500056266 : ZMod 173) (172 : ZMod 173)
      [false, true, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (278295657829462167818818508869875407484495296498079616746 : ZMod 173) = -1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818508869875407484495296498079616746 : ZMod 173) (172 : ZMod 173)
      [false, true, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (469970294355824300514692006760761981954054988288575272266 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692006760761981954054988288575272266 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (330496240279598846442185105759763702652590418886925634266 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185105759763702652590418886925634266 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (1085278811751717849810933692350311439072286768734027576266 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933692350311439072286768734027576266 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (3499654032767706191871649459014752557632490102044875358337627870016641149866773708506 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649459014752557632490102044875358337627870016641149866773708506 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (3658389130608174847961514463974802421186848681725386110396617547492189375410376770906 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514463974802421186848681725386110396617547492189375410376770906 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (5119053051731271487692045103726722479289799749499707347162461583115381119278596810906 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045103726722479289799749499707347162461583115381119278596810906 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (3237439654082724362503600572598749739665260257479866969468528200813576339448439186906 : ZMod 173) = -1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600572598749739665260257479866969468528200813576339448439186906 : ZMod 173) (172 : ZMod 173)
      [false, true, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (8821411118758186716126446244144308027400448339327119352810971743102337016709972749146 : ZMod 173) = -1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446244144308027400448339327119352810971743102337016709972749146 : ZMod 173) (172 : ZMod 173)
      [false, true, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (10296409048553221800776525772975261409835116192039432434175429078943605305239943476826 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525772975261409835116192039432434175429078943605305239943476826 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (4399691944099928122720727114252791809858985173156075957279383362164556197370488321306 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727114252791809858985173156075957279383362164556197370488321306 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (4521707740909404450060453019179227445964506020608532910609189364331033179145500306026 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060453019179227445964506020608532910609189364331033179145500306026 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (4232226994967031463737981224442010935384387052998763684097877277554038047601422799706 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981224442010935384387052998763684097877277554038047601422799706 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (9081081768579095287016795760136348556651021496182764837658309168410863773009278232106 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795760136348556651021496182764837658309168410863773009278232106 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (6811075745522117256335676041715511458225249612863347446562114645183568554687224712026 : ZMod 173) = -1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676041715511458225249612863347446562114645183568554687224712026 : ZMod 173) (172 : ZMod 173)
      [false, true, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (3044406815247572311245084310641373147068336233133739263950430217320194460061461197226 : ZMod 173) = -1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084310641373147068336233133739263950430217320194460061461197226 : ZMod 173) (172 : ZMod 173)
      [false, true, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (9715242977131787389572118931740535428603940591823705026919773915140814190536142166506 : ZMod 173) = -1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118931740535428603940591823705026919773915140814190536142166506 : ZMod 173) (172 : ZMod 173)
      [false, true, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (7165259507757065389910387369953639902486483745238166235179317875147470816902030898906 : ZMod 173) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387369953639902486483745238166235179317875147470816902030898906 : ZMod 173) (1 : ZMod 173)
      [false, true, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (7625793126387131354579805506035987990305020875786264589974994694646594943275478106666 : ZMod 173) = -1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805506035987990305020875786264589974994694646594943275478106666 : ZMod 173) (172 : ZMod 173)
      [false, true, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 173) (13045633086201298870154988766201795264315883003869975863031670461176172436112819868506 : ZMod 173) = -1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988766201795264315883003869975863031670461176172436112819868506 : ZMod 173) (172 : ZMod 173)
      [false, true, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_7 (i : Fin 22) :
    (retainedDatum 7).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 7) (retainedEta 7) (retained_eta_coordinate 7)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum030] <;> decide

private theorem character_row_7 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 7).rationalPrime)
      ((retainedDatum 7).residueMap (eval (shortZ i))) =
        if retainedMatrix 7 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 181) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 7) (retainedEta 7) (retained_eta_coordinate 7)]
  fin_cases i
  · change quadraticChar (ZMod 181) (163672461312259166643125247480082645666510547799037053432 : ZMod 181) = -1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125247480082645666510547799037053432 : ZMod 181) (180 : ZMod 181)
      [false, true, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (221707153455362787238272561961043797757861759629557040632 : ZMod 181) = -1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272561961043797757861759629557040632 : ZMod 181) (180 : ZMod 181)
      [false, true, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (278295657829462167818818512214137011571239551467913289592 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818512214137011571239551467913289592 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (469970294355824300514692012268540370603589189747122672632 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692012268540370603589189747122672632 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (330496240279598846442185109790552642123124073606780136632 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185109790552642123124073606780136632 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (1085278811751717849810933705135727693867763412015148720632 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933705135727693867763412015148720632 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (3499654032767706191871649500960821517181209104389157102080155348178764752197902269112 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649500960821517181209104389157102080155348178764752197902269112 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (3658389130608174847961514508084924525345342910511730742573871561470536356984331593912 : ZMod 181) = -1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514508084924525345342910511730742573871561470536356984331593912 : ZMod 181) (180 : ZMod 181)
      [false, true, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (5119053051731271487692045165014819023209277703946964812350530656956448026641958313912 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045165014819023209277703946964812350530656956448026641958313912 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (3237439654082724362503600613058053124037496985889885773436632575152323098663014665912 : ZMod 181) = -1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600613058053124037496985889885773436632575152323098663014665912 : ZMod 181) (180 : ZMod 181)
      [false, true, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (8821411118758186716126446351572605809050484114313934987412413158522675807902484574392 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446351572605809050484114313934987412413158522675807902484574392 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (10296409048553221800776525898338852708104111976332312054735248492129118484128996717752 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525898338852708104111976332312054735248492129118484128996717752 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (4399691944099928122720727167647686929592154258020369290327457543992606991826513974712 : ZMod 181) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727167647686929592154258020369290327457543992606991826513974712 : ZMod 181) (180 : ZMod 181)
      [false, true, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (4521707740909404450060453074195375428432259604337854848871817182398179116777515596152 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060453074195375428432259604337854848871817182398179116777515596152 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (4232226994967031463737981275783565970323688127109124161394200801697279038081638371512 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981275783565970323688127109124161394200801697279038081638371512 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (9081081768579095287016795870674699058322680870626390453842861570804006531063429576312 : ZMod 181) = -1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795870674699058322680870626390453842861570804006531063429576312 : ZMod 181) (180 : ZMod 181)
      [false, true, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (6811075745522117256335676125192750279616292012747261629679189582768548038896263508152 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676125192750279616292012747261629679189582768548038896263508152 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (3044406815247572311245084347439706269720754522533958662038889896404291399046465298552 : ZMod 181) = -1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084347439706269720754522533958662038889896404291399046465298552 : ZMod 181) (180 : ZMod 181)
      [false, true, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (9715242977131787389572119050017021228028901601707791852583040921485920566932130485112 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572119050017021228028901601707791852583040921485920566932130485112 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (7165259507757065389910387457570600129712923357080610257301667525334092749876416649912 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387457570600129712923357080610257301667525334092749876416649912 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (7625793126387131354579805599057837731361146474291534167514808038271940965557237581432 : ZMod 181) = 1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805599057837731361146474291534167514808038271940965557237581432 : ZMod 181) (1 : ZMod 181)
      [false, true, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 181) (13045633086201298870154988925422543720833910975031094014300450536091576198547806589112 : ZMod 181) = -1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988925422543720833910975031094014300450536091576198547806589112 : ZMod 181) (180 : ZMod 181)
      [false, true, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_8 (i : Fin 22) :
    (retainedDatum 8).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 8) (retainedEta 8) (retained_eta_coordinate 8)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum031] <;> decide

private theorem character_row_8 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 8).rationalPrime)
      ((retainedDatum 8).residueMap (eval (shortZ i))) =
        if retainedMatrix 8 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 193) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 8) (retainedEta 8) (retained_eta_coordinate 8)]
  fin_cases i
  · change quadraticChar (ZMod 193) (163672461312259166643125246195286530386416946311860114973 : ZMod 193) = 1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125246195286530386416946311860114973 : ZMod 193) (1 : ZMod 193)
      [false, false, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (221707153455362787238272560209267180709698884503559535773 : ZMod 193) = -1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272560209267180709698884503559535773 : ZMod 193) (192 : ZMod 193)
      [false, false, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (278295657829462167818818509586502894074475086399519815213 : ZMod 193) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818509586502894074475086399519815213 : ZMod 193) (1 : ZMod 193)
      [false, false, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (469970294355824300514692007941000208093204052437596983773 : ZMod 193) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692007941000208093204052437596983773 : ZMod 193) (192 : ZMod 193)
      [false, false, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (330496240279598846442185106623504189681953651591941724773 : ZMod 193) = -1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185106623504189681953651591941724773 : ZMod 193) (192 : ZMod 193)
      [false, false, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (1085278811751717849810933695090043493671280641845029375773 : ZMod 193) = 1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933695090043493671280641845029375773 : ZMod 193) (1 : ZMod 193)
      [false, false, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (3499654032767706191871649468003195906106893465443661316625415231653232723898720411493 : ZMod 193) = 1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649468003195906106893465443661316625415231653232723898720411493 : ZMod 193) (1 : ZMod 193)
      [false, false, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (3658389130608174847961514473426971443506154970336353166721762038873280560348103958693 : ZMod 193) = -1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514473426971443506154970336353166721762038873280560348103958693 : ZMod 193) (192 : ZMod 193)
      [false, false, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (5119053051731271487692045116859886024414734829001637582121442034948616191900540858693 : ZMod 193) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045116859886024414734829001637582121442034948616191900540858693 : ZMod 193) (1 : ZMod 193)
      [false, false, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (3237439654082724362503600581268600464887622095912384602317228503623846830780169086693 : ZMod 193) = 1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600581268600464887622095912384602317228503623846830780169086693 : ZMod 193) (1 : ZMod 193)
      [false, false, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (8821411118758186716126446267164657552038733741849002397087501114076939002910838037413 : ZMod 193) = 1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446267164657552038733741849002397087501114076939002910838037413 : ZMod 193) (1 : ZMod 193)
      [false, false, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (10296409048553221800776525799838888116605860303930347366610973371989658550720162268453 : ZMod 193) = -1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525799838888116605860303930347366610973371989658550720162268453 : ZMod 193) (192 : ZMod 193)
      [false, false, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (4399691944099928122720727125694555049801315746340189922891922260637228820920727829893 : ZMod 193) = 1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727125694555049801315746340189922891922260637228820920727829893 : ZMod 193) (1 : ZMod 193)
      [false, false, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (4521707740909404450060453030968402013635643965330949712770996528990852146703773251053 : ZMod 193) = -1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060453030968402013635643965330949712770996528990852146703773251053 : ZMod 193) (192 : ZMod 193)
      [false, false, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (4232226994967031463737981235443772728585217216004807321908116799250481047460919005093 : ZMod 193) = -1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981235443772728585217216004807321908116799250481047460919005093 : ZMod 193) (192 : ZMod 193)
      [false, false, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (9081081768579095287016795783823137949865335137876583217243294996225472352687993817293 : ZMod 193) = 1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795783823137949865335137876583217243294996225472352687993817293 : ZMod 193) (1 : ZMod 193)
      [false, false, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (6811075745522117256335676059603491205665445575603972392729021657979673576415042694053 : ZMod 193) = -1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676059603491205665445575603972392729021657979673576415042694053 : ZMod 193) (192 : ZMod 193)
      [false, false, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (3044406815247572311245084318526730244779244649067841593486572326844683760346359744653 : ZMod 193) = 1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084318526730244779244649067841593486572326844683760346359744653 : ZMod 193) (1 : ZMod 193)
      [false, false, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (9715242977131787389572118957085496671336744666458177314592611922353845331612935960493 : ZMod 193) = -1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118957085496671336744666458177314592611922353845331612935960493 : ZMod 193) (192 : ZMod 193)
      [false, false, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (7165259507757065389910387388728702808319929303463659135025368156380104623307256142693 : ZMod 193) = -1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387388728702808319929303463659135025368156380104623307256142693 : ZMod 193) (192 : ZMod 193)
      [false, false, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (7625793126387131354579805525969241506244763285953392286295184572676392166618154976973 : ZMod 193) = 1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805525969241506244763285953392286295184572676392166618154976973 : ZMod 193) (1 : ZMod 193)
      [false, false, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 193) (13045633086201298870154988800320527076425370792564696137788136555072427704311021891493 : ZMod 193) = -1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988800320527076425370792564696137788136555072427704311021891493 : ZMod 193) (192 : ZMod 193)
      [false, false, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_9 (i : Fin 22) :
    (retainedDatum 9).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 9) (retainedEta 9) (retained_eta_coordinate 9)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum032] <;> decide

private theorem character_row_9 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 9).rationalPrime)
      ((retainedDatum 9).residueMap (eval (shortZ i))) =
        if retainedMatrix 9 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 197) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 9) (retainedEta 9) (retained_eta_coordinate 9)]
  fin_cases i
  · change quadraticChar (ZMod 197) (163672461312259166643125245183022924408258149550353602975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125245183022924408258149550353602975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (221707153455362787238272558829079543035485508511467122975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272558829079543035485508511467122975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (278295657829462167818818507516245710592272578937660880975 : ZMod 197) = -1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818507516245710592272578937660880975 : ZMod 197) (196 : ZMod 197)
      [false, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (469970294355824300514692004531423110357845863816058122975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692004531423110357845863816058122975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (330496240279598846442185104128253893819310087141974657975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185104128253893819310087141974657975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (1085278811751717849810933687175262002607481893999992482975 : ZMod 197) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933687175262002607481893999992482975 : ZMod 197) (196 : ZMod 197)
      [false, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (3499654032767706191871649442036581788291612241652543538135441083209503916309240161975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649442036581788291612241652543538135441083209503916309240161975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (3658389130608174847961514446120705379027769507636946283307004153255869071300370041975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514446120705379027769507636946283307004153255869071300370041975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (5119053051731271487692045078919635782941999593595054710910626693513785949571069701975 : ZMod 197) = -1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045078919635782941999593595054710910626693513785949571069701975 : ZMod 197) (196 : ZMod 197)
      [false, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (3237439654082724362503600556222365036467192396791556509727426962701046559360546801975 : ZMod 197) = -1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600556222365036467192396791556509727426962701046559360546801975 : ZMod 197) (196 : ZMod 197)
      [false, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (8821411118758186716126446200661425591971517754606881311077529922722574296117486105975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446200661425591971517754606881311077529922722574296117486105975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (10296409048553221800776525722232855408155801503844597933767454323712019486947235433975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525722232855408155801503844597933767454323712019486947235433975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (4399691944099928122720727092640572356634067143866749351064825841090785582580868541975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727092640572356634067143866749351064825841090785582580868541975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (4521707740909404450060452996910786595918473635494150971696273630963760076635807128975 : ZMod 197) = -1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060452996910786595918473635494150971696273630963760076635807128975 : ZMod 197) (196 : ZMod 197)
      [false, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (4232226994967031463737981203660905326004570216494006125709255657083049728445558681975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981203660905326004570216494006125709255657083049728445558681975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (9081081768579095287016795715394635258356224141657579481464475752726777606945645596975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795715394635258356224141657579481464475752726777606945645596975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (6811075745522117256335676007927105268615211954172653900820306540106863816357603353975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676007927105268615211954172653900820306540106863816357603353975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (3044406815247572311245084295746809740280724572836806278888844437459684611015346148975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084295746809740280724572836806278888844437459684611015346148975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (9715242977131787389572118883866719747885250077811990126797793541925393925288770336975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118883866719747885250077811990126797793541925393925288770336975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (7165259507757065389910387334489632191466922341798735437147641721579558856623631841975 : ZMod 197) = -1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387334489632191466922341798735437147641721579558856623631841975 : ZMod 197) (196 : ZMod 197)
      [false, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (7625793126387131354579805468384286904640164446883575009102206964758013140054162012975 : ZMod 197) = -1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805468384286904640164446883575009102206964758013140054162012975 : ZMod 197) (196 : ZMod 197)
      [false, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 197) (13045633086201298870154988701755301841440812284126765381693621569259164245512715161975 : ZMod 197) = 1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988701755301841440812284126765381693621569259164245512715161975 : ZMod 197) (1 : ZMod 197)
      [false, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_10 (i : Fin 22) :
    (retainedDatum 10).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 10) (retainedEta 10) (retained_eta_coordinate 10)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum037] <;> decide

private theorem character_row_10 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 10).rationalPrime)
      ((retainedDatum 10).residueMap (eval (shortZ i))) =
        if retainedMatrix 10 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 229) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 10) (retainedEta 10) (retained_eta_coordinate 10)]
  fin_cases i
  · change quadraticChar (ZMod 229) (163672461312259166643125243431028221753550955567650749440 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125243431028221753550955567650749440 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (221707153455362787238272556440293247060683850475827133440 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272556440293247060683850475827133440 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (278295657829462167818818503933108277642105116435117296640 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818503933108277642105116435117296640 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (469970294355824300514691998630231979661832030075606973440 : ZMod 229) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514691998630231979661832030075606973440 : ZMod 229) (228 : ZMod 229)
      [false, true, false, false, true, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (330496240279598846442185099809551458672225410621551613440 : ZMod 229) = -1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185099809551458672225410621551613440 : ZMod 229) (228 : ZMod 229)
      [false, true, false, false, true, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (1085278811751717849810933673476601729612244015449640893440 : ZMod 229) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933673476601729612244015449640893440 : ZMod 229) (228 : ZMod 229)
      [false, true, false, false, true, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (3499654032767706191871649397094365045917247243135008958000941518430428317574649175040 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649397094365045917247243135008958000941518430428317574649175040 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (3658389130608174847961514398859860267428533366319138129816970579287295616213235031040 : ZMod 229) = -1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514398859860267428533366319138129816970579287295616213235031040 : ZMod 229) (228 : ZMod 229)
      [false, true, false, false, true, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (5119053051731271487692045013253818057312459702625433610461498627118799499636303191040 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045013253818057312459702625433610461498627118799499636303191040 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (3237439654082724362503600512873111410353485648893257450240920823184483729591539031040 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600512873111410353485648893257450240920823184483729591539031040 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (8821411118758186716126446085559677968772743203026736172027019958889418809679990512640 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446085559677968772743203026736172027019958889418809679990512640 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (10296409048553221800776525587914721874293453547222295125966116577139969962815472163840 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525587914721874293453547222295125966116577139969962815472163840 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (4399691944099928122720727035431756156918832466563919670549612988325300884262339927040 : ZMod 229) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727035431756156918832466563919670549612988325300884262339927040 : ZMod 229) (228 : ZMod 229)
      [false, true, false, false, true, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (4521707740909404450060452937964913757558967645195424667716820212785099790286470691840 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060452937964913757558967645195424667716820212785099790286470691840 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (4232226994967031463737981148652096359997149101849424524159446152282782468133565783040 : ZMod 229) = -1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981148652096359997149101849424524159446152282782468133565783040 : ZMod 229) (228 : ZMod 229)
      [false, true, false, false, true, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (9081081768579095287016795596960688292277060841499417747770209498700542304154566999040 : ZMod 229) = -1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795596960688292277060841499417747770209498700542304154566999040 : ZMod 229) (228 : ZMod 229)
      [false, true, false, false, true, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (6811075745522117256335675918487206531408825644248439919477649228906213392442589731840 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335675918487206531408825644248439919477649228906213392442589731840 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (3044406815247572311245084256320024251723820188107721312064138907913439980381515299840 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084256320024251723820188107721312064138907913439980381515299840 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (9715242977131787389572118757141913534213093717038895529216115108304211907260567895040 : ZMod 229) = -1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118757141913534213093717038895529216115108304211907260567895040 : ZMod 229) (228 : ZMod 229)
      [false, true, false, false, true, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (7165259507757065389910387240614317662293924991461638463804079950948016071177950551040 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387240614317662293924991461638463804079950948016071177950551040 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (7625793126387131354579805368718019324935213175064667501123894121958930203159463869440 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805368718019324935213175064667501123894121958930203159463869440 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 229) (13045633086201298870154988531161642780882306558263344898455905906311334731159647575040 : ZMod 229) = 1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988531161642780882306558263344898455905906311334731159647575040 : ZMod 229) (1 : ZMod 229)
      [false, true, false, false, true, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_11 (i : Fin 22) :
    (retainedDatum 11).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 11) (retainedEta 11) (retained_eta_coordinate 11)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum042] <;> decide

private theorem character_row_11 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 11).rationalPrime)
      ((retainedDatum 11).residueMap (eval (shortZ i))) =
        if retainedMatrix 11 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 11) (retainedEta 11) (retained_eta_coordinate 11)]
  fin_cases i
  · change quadraticChar (ZMod 257) (163672461312259166643125250594739894830325352804036743272 : ZMod 257) = 1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125250594739894830325352804036743272 : ZMod 257) (1 : ZMod 257)
      [false, false, false, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (221707153455362787238272566207774990601844500728667194472 : ZMod 257) = -1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272566207774990601844500728667194472 : ZMod 257) (256 : ZMod 257)
      [false, false, false, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (278295657829462167818818518584159114593650389397074278632 : ZMod 257) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818518584159114593650389397074278632 : ZMod 257) (1 : ZMod 257)
      [false, false, false, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (469970294355824300514692022759546825174171354321452666472 : ZMod 257) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692022759546825174171354321452666472 : ZMod 257) (256 : ZMod 257)
      [false, false, false, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (330496240279598846442185117468245860162276625345504610472 : ZMod 257) = -1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185117468245860162276625345504610472 : ZMod 257) (256 : ZMod 257)
      [false, false, false, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (1085278811751717849810933729488901512525854989584857274472 : ZMod 257) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933729488901512525854989584857274472 : ZMod 257) (256 : ZMod 257)
      [false, false, false, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (3499654032767706191871649580858095725845792825807973332300849153079337726607428560552 : ZMod 257) = -1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649580858095725845792825807973332300849153079337726607428560552 : ZMod 257) (256 : ZMod 257)
      [false, false, false, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (3658389130608174847961514592104204723742886034933636278760067122756690722585341661352 : ZMod 257) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514592104204723742886034933636278760067122756690722585341661352 : ZMod 257) (1 : ZMod 257)
      [false, false, false, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (5119053051731271487692045281754050535437594425504834667294235494229486862780189181352 : ZMod 257) = -1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045281754050535437594425504834667294235494229486862780189181352 : ZMod 257) (256 : ZMod 257)
      [false, false, false, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (3237439654082724362503600690123392903794426904191284538824641610546403685925215773352 : ZMod 257) = -1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600690123392903794426904191284538824641610546403685925215773352 : ZMod 257) (256 : ZMod 257)
      [false, false, false, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (8821411118758186716126446556197934916956431384265160160768293833933243113677364619432 : ZMod 257) = 1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446556197934916956431384265160160768293833933243113677364619432 : ZMod 257) (1 : ZMod 257)
      [false, false, false, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (10296409048553221800776526137126645657189225300081019964802995772776424758401139405992 : ZMod 257) = -1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776526137126645657189225300081019964802995772776424758401139405992 : ZMod 257) (256 : ZMod 257)
      [false, false, false, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (4399691944099928122720727269352249062417782857775859826651333496327904735597667338152 : ZMod 257) = 1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727269352249062417782857775859826651333496327904735597667338152 : ZMod 257) (1 : ZMod 257)
      [false, false, false, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (4521707740909404450060453178988038252180941947025805458053603807163394083558123292392 : ZMod 257) = 1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060453178988038252180941947025805458053603807163394083558123292392 : ZMod 257) (1 : ZMod 257)
      [false, false, false, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (4232226994967031463737981373577004132113330292165663304517172903858659972778226550952 : ZMod 257) = -1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981373577004132113330292165663304517172903858659972778226550952 : ZMod 257) (256 : ZMod 257)
      [false, false, false, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (9081081768579095287016796081223938109126996447579437398590953784952640427228651531752 : ZMod 257) = 1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016796081223938109126996447579437398590953784952640427228651531752 : ZMod 257) (1 : ZMod 257)
      [false, false, false, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (6811075745522117256335676284197014701314337710704868535264552625937111706869598644392 : ZMod 257) = 1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676284197014701314337710704868535264552625937111706869598644392 : ZMod 257) (1 : ZMod 257)
      [false, false, false, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (3044406815247572311245084417531769360487624747789144302673996472250416328429662882792 : ZMod 257) = 1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084417531769360487624747789144302673996472250416328429662882792 : ZMod 257) (1 : ZMod 257)
      [false, false, false, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (9715242977131787389572119275305565607887207301052699820218328039188367941675216696552 : ZMod 257) = -1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572119275305565607887207301052699820218328039188367941675216696552 : ZMod 257) (256 : ZMod 257)
      [false, false, false, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (7165259507757065389910387624460048181573685616312890013467741845976599696098657437352 : ZMod 257) = -1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387624460048181573685616312890013467741845976599696098657437352 : ZMod 257) (256 : ZMod 257)
      [false, false, false, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (7625793126387131354579805776242313428611858217287786899641482628780810158665943031272 : ZMod 257) = 1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805776242313428611858217287786899641482628780810158665943031272 : ZMod 257) (1 : ZMod 257)
      [false, false, false, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 257) (13045633086201298870154989228700159828488980334793948415947668374258483745426091280552 : ZMod 257) = 1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154989228700159828488980334793948415947668374258483745426091280552 : ZMod 257) (1 : ZMod 257)
      [false, false, false, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_12 (i : Fin 22) :
    (retainedDatum 12).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 12) (retainedEta 12) (retained_eta_coordinate 12)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum045] <;> decide

private theorem character_row_12 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 12).rationalPrime)
      ((retainedDatum 12).residueMap (eval (shortZ i))) =
        if retainedMatrix 12 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 269) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 12) (retainedEta 12) (retained_eta_coordinate 12)]
  fin_cases i
  · change quadraticChar (ZMod 269) (163672461312259166643125244443291827731849194700129165438 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125244443291827731849194700129165438 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (221707153455362787238272557820480884735036668838891450238 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272557820480884735036668838891450238 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (278295657829462167818818506003365461124447066267948134878 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818506003365461124447066267948134878 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (469970294355824300514692002039809077397329661068117738238 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692002039809077397329661068117738238 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (330496240279598846442185102304801754535008417442490584238 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185102304801754535008417442490584238 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (1085278811751717849810933681391383220676182205665649690238 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933681391383220676182205665649690238 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (3499654032767706191871649423060979163733747908833234802723375295836089507814591888558 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649423060979163733747908833234802723375295836089507814591888558 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (3658389130608174847961514426166126331908323414811762684886585311104866852806970611758 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514426166126331908323414811762684886585311104866852806970611758 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (5119053051731271487692045051194068298787721134206507301432662992908505885767622411758 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045051194068298787721134206507301432662992908505885767622411758 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (3237439654082724362503600537919346838774900773954089913321724766172908272025553379758 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600537919346838774900773954089913321724766172908272025553379758 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (8821411118758186716126446152062909928843774865013313567212147528716648804917177068078 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446152062909928843774865013313567212147528716648804917177068078 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (10296409048553221800776525665520754582747992669442358316837350518303256146349819542318 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525665520754582747992669442358316837350518303256146349819542318 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (4399691944099928122720727068485738850087941151343169006955055852544090522810984878958 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727068485738850087941151343169006955055852544090522810984878958 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (4521707740909404450060452972022529175278119813096960393656867269526472629777246157918 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060452972022529175278119813096960393656867269526472629777246157918 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (4232226994967031463737981180434963762579494411460388694230976991679760240293801370158 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981180434963762579494411460388694230976991679760240293801370158 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (9081081768579095287016795665389190983790116069883131569935680205329435680506776083358 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795665389190983790116069883131569935680205329435680506776083358 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (6811075745522117256335675970163592468461866931099294030748951436537113981463062415918 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335675970163592468461866931099294030748951436537113981463062415918 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (3044406815247572311245084279099944756223567040785483543470550886623673351319095039518 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084279099944756223567040785483543470550886623673351319095039518 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (9715242977131787389572118830360690457668813432293188778235466090038582557490107982558 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118830360690457668813432293188778235466090038582557490107982558 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (7165259507757065389910387294853388279149928161986500055963825931245013443714648515758 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387294853388279149928161986500055963825931245013443714648515758 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (7625793126387131354579805426302973926543052124602191010899107685974569810160963137438 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805426302973926543052124602191010899107685974569810160963137438 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (13045633086201298870154988629726868015872612194036761114825535091306799623334816768558 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988629726868015872612194036761114825535091306799623334816768558 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_13 (i : Fin 22) :
    (retainedDatum 13).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 13) (retainedEta 13) (retained_eta_coordinate 13)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum046] <;> decide

private theorem character_row_13 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 13).rationalPrime)
      ((retainedDatum 13).residueMap (eval (shortZ i))) =
        if retainedMatrix 13 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 269) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 13) (retainedEta 13) (retained_eta_coordinate 13)]
  fin_cases i
  · change quadraticChar (ZMod 269) (163672461312259166643125244988356846335532112712648130360 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125244988356846335532112712648130360 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (221707153455362787238272558563658843482748975667879746360 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272558563658843482748975667879746360 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (278295657829462167818818507118119329153384290042195327160 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818507118119329153384290042195327160 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (469970294355824300514692003875735206947196867005269506360 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692003875735206947196867005269506360 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (330496240279598846442185103648398067691875441133411386360 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185103648398067691875441133411386360 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (1085278811751717849810933685653188638941363558876992706360 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933685653188638941363558876992706360 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (3499654032767706191871649437043002150250184097910986628804490208100249288164780896760 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649437043002150250184097910986628804490208100249288164780896760 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (3658389130608174847961514440869500366628047849941379583744042228994920103500881440760 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514440869500366628047849941379583744042228994920103500881440760 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (5119053051731271487692045071623433813427954233281785169872709207397567456575817600760 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045071623433813427954233281785169872709207397567456575817600760 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (3237439654082724362503600551405781300232471825070074847078926611395573224420334560760 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600551405781300232471825070074847078926611395573224420334560760 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (8821411118758186716126446187872342522727735046131647963557935571158862615132764551160 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446187872342522727735046131647963557935571158862615132764551160 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (10296409048553221800776525707308618348838379966258600159626219582295700915362542803960 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525707308618348838379966258600159626219582295700915362542803960 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (4399691944099928122720727086284037223332630611628208417496792059195678430638513984760 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727086284037223332630611628208417496792059195678430638513984760 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (4521707740909404450060452990361245169434357061466203005624909774405012804611153035960 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060452990361245169434357061466203005624909774405012804611153035960 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (4232226994967031463737981197548815440892868464100094346364327745699761968550223648760 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981197548815440892868464100094346364327745699761968550223648760 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (9081081768579095287016795702235307817681304835418432505505790263959427122972972152760 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795702235307817681304835418432505505790263959427122972972152760 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (6811075745522117256335675997989338742259333539399559732924922269040229218608051795960 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335675997989338742259333539399559732924922269040229218608051795960 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (3044406815247572311245084291366055797107904174227797790859012705892824677988983787960 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084291366055797107904174227797790859012705892824677988983787960 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (9715242977131787389572118869786185724144481344421422140458304836441211062482887576760 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118869786185724144481344421422140458304836441211062482887576760 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (7165259507757065389910387324059041688225890892706175244647854722110367914327060320760 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387324059041688225890892706175244647854722110367914327060320760 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (7625793126387131354579805457310257173562282824000258320784447129529271222424563730360 : ZMod 269) = 1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805457310257173562282824000258320784447129529271222424563730360 : ZMod 269) (1 : ZMod 269)
      [false, true, true, false, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 269) (13045633086201298870154988682800450834712881041032962755953955393557275213161758496760 : ZMod 269) = -1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988682800450834712881041032962755953955393557275213161758496760 : ZMod 269) (268 : ZMod 269)
      [false, true, true, false, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_14 (i : Fin 22) :
    (retainedDatum 14).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 14) (retainedEta 14) (retained_eta_coordinate 14)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum050] <;> decide

private theorem character_row_14 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 14).rationalPrime)
      ((retainedDatum 14).residueMap (eval (shortZ i))) =
        if retainedMatrix 14 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 281) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 14) (retainedEta 14) (retained_eta_coordinate 14)]
  fin_cases i
  · change quadraticChar (ZMod 281) (163672461312259166643125247674748723739272885749846782047 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125247674748723739272885749846782047 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (221707153455362787238272562226464497310634593586248673247 : ZMod 281) = 1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272562226464497310634593586248673247 : ZMod 281) (1 : ZMod 281)
      [false, false, true, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (278295657829462167818818512612263393010164141476483099407 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818512612263393010164141476483099407 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (469970294355824300514692012924228274014274487671015545247 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692012924228274014274487671015545247 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (330496240279598846442185110270408468250595020728447664247 : ZMod 281) = 1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185110270408468250595020728447664247 : ZMod 281) (1 : ZMod 281)
      [false, false, true, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (1085278811751717849810933706657801057533918048251252753247 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933706657801057533918048251252753247 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (3499654032767706191871649505954401155222954706147853714603853977935134008883597630327 : ZMod 281) = 1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649505954401155222954706147853714603853977935134008883597630327 : ZMod 281) (1 : ZMod 281)
      [false, false, true, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (3658389130608174847961514513336129537745430224839416092195742499411692201211085091127 : ZMod 281) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514513336129537745430224839416092195742499411692201211085091127 : ZMod 281) (1 : ZMod 281)
      [false, false, true, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (5119053051731271487692045172311020992723980710371775351921100988255960722362484911127 : ZMod 281) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045172311020992723980710371775351921100988255960722362484911127 : ZMod 281) (1 : ZMod 281)
      [false, false, true, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (3237439654082724362503600617874636860272474094116409896171633551788930024817717403127 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600617874636860272474094116409896171633551788930024817717403127 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (8821411118758186716126446364361688878295260159602807787320581278035935063977956465207 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446364361688878295260159602807787320581278035935063977956465207 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (10296409048553221800776525913263089767422699878771457625387830499048725355486290563767 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525913263089767422699878771457625387830499048725355486290563767 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (4399691944099928122720727174004222062894075026561662092360102177186713413244709427927 : ZMod 281) = 1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727174004222062894075026561662092360102177186713413244709427927 : ZMod 281) (1 : ZMod 281)
      [false, false, true, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (4521707740909404450060453080744916854916892111415713682903988567878412704808934105167 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060453080744916854916892111415713682903988567878412704808934105167 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (4232226994967031463737981281895655855435832001553904814102674956574209056440308700727 : ZMod 281) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981281895655855435832001553904814102674956574209056440308700727 : ZMod 281) (1 : ZMod 281)
      [false, false, true, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (9081081768579095287016795883834026498998626981106763609315427399146574013913876716527 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795883834026498998626981106763609315427399146574013913876716527 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (6811075745522117256335676135130516805972901348683292756334255616871379835921315482167 : ZMod 281) = 1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676135130516805972901348683292756334255616871379835921315482167 : ZMod 281) (1 : ZMod 281)
      [false, false, true, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (3044406815247572311245084351820460212893894288565048950725527816514497431086107275567 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084351820460212893894288565048950725527816514497431086107275567 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (9715242977131787389572119064097555251770770264752536210233048444665446042820817341327 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572119064097555251770770264752536210233048444665446042820817341327 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (7165259507757065389910387468001190632954734810959022050379005067639136796176061067127 : ZMod 281) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387468001190632954734810959022050379005067639136796176061067127 : ZMod 281) (1 : ZMod 281)
      [false, false, true, true, false, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (7625793126387131354579805610131867462439871597007352891587447481906168075614781720047 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805610131867462439871597007352891587447481906168075614781720047 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 281) (13045633086201298870154988944377394727563338371108927978872067928935939157769599350327 : ZMod 281) = -1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988944377394727563338371108927978872067928935939157769599350327 : ZMod 281) (280 : ZMod 281)
      [false, false, true, true, false, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_15 (i : Fin 22) :
    (retainedDatum 15).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 15) (retainedEta 15) (retained_eta_coordinate 15)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum054] <;> decide

private theorem character_row_15 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 15).rationalPrime)
      ((retainedDatum 15).residueMap (eval (shortZ i))) =
        if retainedMatrix 15 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 317) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 15) (retainedEta 15) (retained_eta_coordinate 15)]
  fin_cases i
  · change quadraticChar (ZMod 317) (163672461312259166643125246779284764604790967594110612818 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125246779284764604790967594110612818 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (221707153455362787238272561005529279368104393803455745618 : ZMod 317) = -1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272561005529279368104393803455745618 : ZMod 317) (316 : ZMod 317)
      [false, true, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (278295657829462167818818510780882038391335863855050556658 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818510780882038391335863855050556658 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (469970294355824300514692009908063918325346953639096913618 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692009908063918325346953639096913618 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (330496240279598846442185108063071668064453500386765619618 : ZMod 317) = -1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185108063071668064453500386765619618 : ZMod 317) (316 : ZMod 317)
      [false, true, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (1085278811751717849810933699656263584669831557983162785618 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933699656263584669831557983162785618 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (3499654032767706191871649482983934820232891162157657426928335104282885079824483487138 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649482983934820232891162157657426928335104282885079824483487138 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (3658389130608174847961514489180586480707293328421788837157140901358831241290539042338 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514489180586480707293328421788837157140901358831241290539042338 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (5119053051731271487692045138748491932960420111178334133824114610159494352260794442338 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045138748491932960420111178334133824114610159494352260794442338 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (3237439654082724362503600595718351673593168293802455565332732932343210026282183090338 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600595718351673593168293802455565332732932343210026282183090338 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (8821411118758186716126446305531906759775442732618153452536999741829124451116671181858 : ZMod 317) = -1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446305531906759775442732618153452536999741829124451116671181858 : ZMod 317) (316 : ZMod 317)
      [false, true, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (10296409048553221800776525844611599294564419584149773241635599346573820962659707038498 : ZMod 317) = -1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525844611599294564419584149773241635599346573820962659707038498 : ZMod 317) (316 : ZMod 317)
      [false, true, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (4399691944099928122720727144764160449708238681832568839119320264126673318363440781538 : ZMod 317) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727144764160449708238681832568839119320264126673318363440781538 : ZMod 317) (316 : ZMod 317)
      [false, true, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (4521707740909404450060453050617026293090778088001614168233890635703686779322178410098 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060453050617026293090778088001614168233890635703686779322178410098 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (4232226994967031463737981253780042383922708528699168325714419942731112071234765384738 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981253780042383922708528699168325714419942731112071234765384738 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (9081081768579095287016795823301120271895634539800641621860927898330282211247967429938 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795823301120271895634539800641621860927898330282211247967429938 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (6811075745522117256335676089416790784737025473818470229403933192327308286388620248098 : ZMod 317) = -1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676089416790784737025473818470229403933192327308286388620248098 : ZMod 317) (316 : ZMod 317)
      [false, true, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (3044406815247572311245084331668992074299429415109276775406450126382369490608225707698 : ZMod 317) = -1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084331668992074299429415109276775406450126382369490608225707698 : ZMod 317) (316 : ZMod 317)
      [false, true, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (9715242977131787389572118999327098742564986994922261690207528800971735006509209521138 : ZMod 317) = -1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118999327098742564986994922261690207528800971735006509209521138 : ZMod 317) (316 : ZMod 317)
      [false, true, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (7165259507757065389910387420020474318047233200379268985482938433584344995610379986338 : ZMod 317) = -1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387420020474318047233200379268985482938433584344995610379986338 : ZMod 317) (316 : ZMod 317)
      [false, true, true, true, true, false, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (7625793126387131354579805559191330699482960375921607306116068314201744354832371904818 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805559191330699482960375921607306116068314201744354832371904818 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 317) (13045633086201298870154988857185080096617238998267860446798617841359700120984277167138 : ZMod 317) = 1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988857185080096617238998267860446798617841359700120984277167138 : ZMod 317) (1 : ZMod 317)
      [false, true, true, true, true, false, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_16 (i : Fin 22) :
    (retainedDatum 16).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 16) (retainedEta 16) (retained_eta_coordinate 16)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum056] <;> decide

private theorem character_row_16 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 16).rationalPrime)
      ((retainedDatum 16).residueMap (eval (shortZ i))) =
        if retainedMatrix 16 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 337) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 16) (retainedEta 16) (retained_eta_coordinate 16)]
  fin_cases i
  · change quadraticChar (ZMod 337) (163672461312259166643125247090750489521116671146221820202 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125247090750489521116671146221820202 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (221707153455362787238272561430202398652446890964977999402 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272561430202398652446890964977999402 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (278295657829462167818818511417884248693521170699577893962 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818511417884248693521170699577893962 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (469970294355824300514692010957164563782349393148141151402 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692010957164563782349393148141151402 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (330496240279598846442185108830840989868312978612249305402 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185108830840989868312978612249305402 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (1085278811751717849810933702091580966535584938791744879402 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933702091580966535584938791744879402 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (3499654032767706191871649490973662241098861757536695823457420633188169424205251130682 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649490973662241098861757536695823457420633188169424205251130682 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (3658389130608174847961514497582514500546485806546692322113817719007382778832239383482 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514497582514500546485806546692322113817719007382778832239383482 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (5119053051731271487692045150422415084182241304864324791414345484144847778353878303482 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045150422415084182241304864324791414345484144847778353878303482 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (3237439654082724362503600603424885651568467115256593693675132875056368376602646375482 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600603424885651568467115256593693675132875056368376602646375482 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (8821411118758186716126446325994439670564511189715493446202525257981035066316625336762 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446325994439670564511189715493446202525257981035066316625336762 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (10296409048553221800776525868490378589471138787670918529431288117484292742182353089722 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525868490378589471138787670918529431288117484292742182353089722 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (4399691944099928122720727154934616662990057508885794386920369281491264532657041852282 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727154934616662990057508885794386920369281491264532657041852282 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (4521707740909404450060453061096292575464853587044514435205939634694495968231115442122 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060453061096292575464853587044514435205939634694495968231115442122 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (4232226994967031463737981263559386200100993421164757050477649274055431583446474097082 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981263559386200100993421164757050477649274055431583446474097082 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (9081081768579095287016795844356044176974488404630062281781076534493066148620545279882 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795844356044176974488404630062281781076534493066148620545279882 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (6811075745522117256335676105317217226905706977446416672217434660740928321600740424122 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676105317217226905706977446416672217434660740928321600740424122 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (3044406815247572311245084338678198383375625727056104572746487148236888294903919008522 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084338678198383375625727056104572746487148236888294903919008522 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (9715242977131787389572119021855953180549127514213510062481244472219612046421368356682 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572119021855953180549127514213510062481244472219612046421368356682 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (7165259507757065389910387436709419123232110942758521803386738047450015047891374599482 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387436709419123232110942758521803386738047450015047891374599482 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (7625793126387131354579805576909778269206735506034150086295841390813727041968239928202 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805576909778269206735506034150086295841390813727041968239928202 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (13045633086201298870154988887512841707380447083309951702853293945503510302321360650682 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988887512841707380447083309951702853293945503510302321360650682 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_17 (i : Fin 22) :
    (retainedDatum 17).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 17) (retainedEta 17) (retained_eta_coordinate 17)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum057] <;> decide

private theorem character_row_17 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 17).rationalPrime)
      ((retainedDatum 17).residueMap (eval (shortZ i))) =
        if retainedMatrix 17 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 337) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 17) (retainedEta 17) (retained_eta_coordinate 17)]
  fin_cases i
  · change quadraticChar (ZMod 337) (163672461312259166643125243119562496837238504802863318056 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125243119562496837238504802863318056 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (221707153455362787238272556015620127776354606101628655656 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272556015620127776354606101628655656 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (278295657829462167818818503296106067339933062377913735336 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818503296106067339933062377913735336 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (469970294355824300514691997581131334204842843353886511656 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514691997581131334204842843353886511656 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (330496240279598846442185099041782136868379185183391703656 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185099041782136868379185183391703656 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (1085278811751717849810933671041284347746503887428382575656 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933671041284347746503887428382575656 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (3499654032767706191871649389104637625051392545127307278510478185666154075677189947496 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649389104637625051392545127307278510478185666154075677189947496 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (3658389130608174847961514390457932247589474381885325580596085941236279922446567905896 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514390457932247589474381885325580596085941236279922446567905896 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (5119053051731271487692045001579894906090878601964291253922871172803537607871494145896 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045001579894906090878601964291253922871172803537607871494145896 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (3237439654082724362503600505166577432378280483623499902565021108766818595111286561896 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600505166577432378280483623499902565021108766818595111286561896 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (8821411118758186716126446065097145057984037392702629629233513437385755721894119813736 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446065097145057984037392702629629233513437385755721894119813736 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (10296409048553221800776525564035942579387160159441187922611078395222762165749490048616 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776525564035942579387160159441187922611078395222762165749490048616 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (4399691944099928122720727025261299943637190424192651154092786980165106228666268072296 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727025261299943637190424192651154092786980165106228666268072296 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (4521707740909404450060452927485647475185080502662809320793954914829118938967304795816 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060452927485647475185080502662809320793954914829118938967304795816 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (4232226994967031463737981138872752543819025619021454594433701957472014891551328686696 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981138872752543819025619021454594433701957472014891551328686696 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (9081081768579095287016795575905764387198581841710444740688461621430297906054827165096 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016795575905764387198581841710444740688461621430297906054827165096 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (6811075745522117256335675902586780089240410984854581572719269673981998683950096691816 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335675902586780089240410984854581572719269673981998683950096691816 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (3044406815247572311245084249310817942647740470616574172106745415209666577312892335016 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084249310817942647740470616574172106745415209666577312892335016 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (9715242977131787389572118734613059096229354759367425832182747576849872646727845475496 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572118734613059096229354759367425832182747576849872646727845475496 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (7165259507757065389910387223925372857109332012734363214365100376530355882263157153896 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387223925372857109332012734363214365100376530355882263157153896 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (7625793126387131354579805350999571755211745989335419114949870743653711951354433222056 : ZMod 337) = -1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805350999571755211745989335419114949870743653711951354433222056 : ZMod 337) (336 : ZMod 337)
      [false, false, false, true, false, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 337) (13045633086201298870154988500833881170119644687802725401022418341759221380267472507496 : ZMod 337) = 1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154988500833881170119644687802725401022418341759221380267472507496 : ZMod 337) (1 : ZMod 337)
      [false, false, false, true, false, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_18 (i : Fin 22) :
    (retainedDatum 18).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 18) (retainedEta 18) (retained_eta_coordinate 18)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum062] <;> decide

private theorem character_row_18 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 18).rationalPrime)
      ((retainedDatum 18).residueMap (eval (shortZ i))) =
        if retainedMatrix 18 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 353) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 18) (retainedEta 18) (retained_eta_coordinate 18)]
  fin_cases i
  · change quadraticChar (ZMod 353) (163672461312259166643125254799527181201480640675715834956 : ZMod 353) = 1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125254799527181201480640675715834956 : ZMod 353) (1 : ZMod 353)
      [false, false, false, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (221707153455362787238272571940862100941226502327395412556 : ZMod 353) = 1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272571940862100941226502327395412556 : ZMod 353) (1 : ZMod 353)
      [false, false, false, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (278295657829462167818818527183688953673910321716371124236 : ZMod 353) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818527183688953673910321716371124236 : ZMod 353) (1 : ZMod 353)
      [false, false, false, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (469970294355824300514692036922405538844462577611727668556 : ZMod 353) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692036922405538844462577611727668556 : ZMod 353) (352 : ZMod 353)
      [false, false, false, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (330496240279598846442185127833131704515137871307712160556 : ZMod 353) = -1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185127833131704515137871307712160556 : ZMod 353) (352 : ZMod 353)
      [false, false, false, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (1085278811751717849810933762365686167714283920418893332556 : ZMod 353) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933762365686167714283920418893332556 : ZMod 353) (352 : ZMod 353)
      [false, false, false, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (3499654032767706191871649688719415907543027208671909929914234668151515283053612420396 : ZMod 353) = 1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649688719415907543027208671909929914234668151515283053612420396 : ZMod 353) (1 : ZMod 353)
      [false, false, false, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (3658389130608174847961514705530232991579622650379645126905748002332013453656718538796 : ZMod 353) = 1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514705530232991579622650379645126905748002332013453656718538796 : ZMod 353) (1 : ZMod 353)
      [false, false, false, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (5119053051731271487692045439352013076945918036817898291888878392416125905298110778796 : ZMod 353) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045439352013076945918036817898291888878392416125905298110778796 : ZMod 353) (1 : ZMod 353)
      [false, false, false, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (3237439654082724362503600794161601606466319756371925104365053899646609765065271594796 : ZMod 353) = 1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600794161601606466319756371925104365053899646609765065271594796 : ZMod 353) (1 : ZMod 353)
      [false, false, false, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (8821411118758186716126446832442129212629605257408607525147540343596807987439086062636 : ZMod 353) = -1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446832442129212629605257408607525147540343596807987439086062636 : ZMod 353) (352 : ZMod 353)
      [false, false, false, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (10296409048553221800776526459490166138454298613437790877170714837247593821651197609516 : ZMod 353) = 1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776526459490166138454298613437790877170714837247593821651197609516 : ZMod 353) (1 : ZMod 353)
      [false, false, false, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (4399691944099928122720727406653407941732452181318554863226255235662315313167736065196 : ZMod 353) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727406653407941732452181318554863226255235662315313167736065196 : ZMod 353) (352 : ZMod 353)
      [false, false, false, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (4521707740909404450060453320458133064241738452258652748468689231010365623747852136716 : ZMod 353) = 1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060453320458133064241738452258652748468689231010365623747852136716 : ZMod 353) (1 : ZMod 353)
      [false, false, false, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (4232226994967031463737981505598145650529411778847038665748179296381945008870409239596 : ZMod 353) = -1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981505598145650529411778847038665748179296381945008870409239596 : ZMod 353) (352 : ZMod 353)
      [false, false, false, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (9081081768579095287016796365465410827712972422482229835136238577610312002760836377996 : ZMod 353) = -1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016796365465410827712972422482229835136238577610312002760836377996 : ZMod 353) (352 : ZMod 353)
      [false, false, false, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (6811075745522117256335676498852771670606806140641273096226841499610434789321451932716 : ZMod 353) = 1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676498852771670606806140641273096226841499610434789321451932716 : ZMod 353) (1 : ZMod 353)
      [false, false, false, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (3044406815247572311245084512156054533022946189665917180484447761302983143587807755916 : ZMod 353) = 1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084512156054533022946189665917180484447761302983143587807755916 : ZMod 353) (1 : ZMod 353)
      [false, false, false, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (9715242977131787389572119579445100520696080619816237046622104904004087009330157648396 : ZMod 353) = 1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572119579445100520696080619816237046622104904004087009330157648396 : ZMod 353) (1 : ZMod 353)
      [false, false, false, false, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (7165259507757065389910387849760803051585828571737258711677870194623188018845162986796 : ZMod 353) = -1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387849760803051585828571737258711677870194623188018845162986796 : ZMod 353) (352 : ZMod 353)
      [false, false, false, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (7625793126387131354579806015441355619900442248086045845614793205290489343495030338956 : ZMod 353) = -1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579806015441355619900442248086045845614793205290489343495030338956 : ZMod 353) (352 : ZMod 353)
      [false, false, false, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 353) (13045633086201298870154989638124941573823542456306390561619887871620487665889738980396 : ZMod 353) = -1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154989638124941573823542456306390561619887871620487665889738980396 : ZMod 353) (352 : ZMod 353)
      [false, false, false, false, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_19 (i : Fin 22) :
    (retainedDatum 19).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 19) (retainedEta 19) (retained_eta_coordinate 19)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum065] <;> decide

private theorem character_row_19 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 19).rationalPrime)
      ((retainedDatum 19).residueMap (eval (shortZ i))) =
        if retainedMatrix 19 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 373) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 19) (retainedEta 19) (retained_eta_coordinate 19)]
  fin_cases i
  · change quadraticChar (ZMod 373) (163672461312259166643125249465676642008415922794262352505 : ZMod 373) = -1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125249465676642008415922794262352505 : ZMod 373) (372 : ZMod 373)
      [false, true, false, true, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (221707153455362787238272564668334933195874193884777760505 : ZMod 373) = 1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272564668334933195874193884777760505 : ZMod 373) (1 : ZMod 373)
      [false, true, false, true, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (278295657829462167818818516275026102247999897452291416905 : ZMod 373) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818516275026102247999897452291416905 : ZMod 373) (1 : ZMod 373)
      [false, true, false, true, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (469970294355824300514692018956556985392308756467796040505 : ZMod 373) = 1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692018956556985392308756467796040505 : ZMod 373) (1 : ZMod 373)
      [false, true, false, true, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (330496240279598846442185114685082068623057262144754985505 : ZMod 373) = -1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185114685082068623057262144754985505 : ZMod 373) (372 : ZMod 373)
      [false, true, false, true, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (1085278811751717849810933720660876003262270229520375920505 : ZMod 373) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933720660876003262270229520375920505 : ZMod 373) (372 : ZMod 373)
      [false, true, false, true, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (3499654032767706191871649551895333825204648928149364507303217942624594557102213628705 : ZMod 373) = 1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649551895333825204648928149364507303217942624594557102213628705 : ZMod 373) (1 : ZMod 373)
      [false, true, false, true, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (3658389130608174847961514561647215651823509084541161081135179080510181399923278500705 : ZMod 373) = -1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514561647215651823509084541161081135179080510181399923278500705 : ZMod 373) (372 : ZMod 373)
      [false, true, false, true, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (5119053051731271487692045239436079112254348384007693511030233027814044209352538360705 : ZMod 373) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045239436079112254348384007693511030233027814044209352538360705 : ZMod 373) (1 : ZMod 373)
      [false, true, false, true, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (3237439654082724362503600662187207233632352089237464670339937877632473940423810540705 : ZMod 373) = 1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600662187207233632352089237464670339937877632473940423810540705 : ZMod 373) (1 : ZMod 373)
      [false, true, false, true, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (8821411118758186716126446482021253115339798628636273118678957712867164160386612023905 : ZMod 373) = -1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446482021253115339798628636273118678957712867164160386612023905 : ZMod 373) (372 : ZMod 373)
      [false, true, false, true, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (10296409048553221800776526050566070713145018237369254404241959463863973208270869966305 : ZMod 373) = -1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776526050566070713145018237369254404241959463863973208270869966305 : ZMod 373) (372 : ZMod 373)
      [false, true, false, true, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (4399691944099928122720727232484345289268138152371528457452681475592329679308620032705 : ZMod 373) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727232484345289268138152371528457452681475592329679308620032705 : ZMod 373) (372 : ZMod 373)
      [false, true, false, true, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (4521707740909404450060453141000697978571667065839504457257059694046630337974568247305 : ZMod 373) = 1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060453141000697978571667065839504457257059694046630337974568247305 : ZMod 373) (1 : ZMod 373)
      [false, true, false, true, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (4232226994967031463737981338126882798464261486276397149864310091030605286884685444705 : ZMod 373) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981338126882798464261486276397149864310091030605286884685444705 : ZMod 373) (1 : ZMod 373)
      [false, true, false, true, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (9081081768579095287016796004899838953209680691005060629126280140586974867674070201705 : ZMod 373) = -1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016796004899838953209680691005060629126280140586974867674070201705 : ZMod 373) (372 : ZMod 373)
      [false, true, false, true, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (6811075745522117256335676226557968848448261296534737717722853296185829744108620702305 : ZMod 373) = -1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676226557968848448261296534737717722853296185829744108620702305 : ZMod 373) (372 : ZMod 373)
      [false, true, false, true, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (3044406815247572311245084392123396490084400595290362190320297873556223737329647563305 : ZMod 373) = -1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084392123396490084400595290362190320297873556223737329647563305 : ZMod 373) (372 : ZMod 373)
      [false, true, false, true, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (9715242977131787389572119193638468270187766615880527337229664752739400697487716693705 : ZMod 373) = 1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572119193638468270187766615880527337229664752739400697487716693705 : ZMod 373) (1 : ZMod 373)
      [false, true, false, true, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (7165259507757065389910387563962623262773588531934398779847617999589201593259100540705 : ZMod 373) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387563962623262773588531934398779847617999589201593259100540705 : ZMod 373) (1 : ZMod 373)
      [false, true, false, true, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (7625793126387131354579805712012940988357857982796433477129690868332569403609619782505 : ZMod 373) = -1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805712012940988357857982796433477129690868332569403609619782505 : ZMod 373) (372 : ZMod 373)
      [false, true, false, true, true, true, false, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 373) (13045633086201298870154989118762023989462922887870963779157647922045709156051831428705 : ZMod 373) = 1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154989118762023989462922887870963779157647922045709156051831428705 : ZMod 373) (1 : ZMod 373)
      [false, true, false, true, true, true, false, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_20 (i : Fin 22) :
    (retainedDatum 20).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 20) (retainedEta 20) (retained_eta_coordinate 20)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum069] <;> decide

private theorem character_row_20 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 20).rationalPrime)
      ((retainedDatum 20).residueMap (eval (shortZ i))) =
        if retainedMatrix 20 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 397) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 20) (retainedEta 20) (retained_eta_coordinate 20)]
  fin_cases i
  · change quadraticChar (ZMod 397) (163672461312259166643125250010741660612280922580447109427 : ZMod 397) = -1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125250010741660612280922580447109427 : ZMod 397) (396 : ZMod 397)
      [false, true, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (221707153455362787238272565411512891943768582487431848627 : ZMod 397) = -1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272565411512891943768582487431848627 : ZMod 397) (396 : ZMod 397)
      [false, true, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (278295657829462167818818517389779970277119203000204401187 : ZMod 397) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818517389779970277119203000204401187 : ZMod 397) (1 : ZMod 397)
      [false, true, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (469970294355824300514692020792483114942358044178613600627 : ZMod 397) = 1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692020792483114942358044178613600627 : ZMod 397) (1 : ZMod 397)
      [false, true, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (330496240279598846442185116028678381780106367609341579627 : ZMod 397) = 1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185116028678381780106367609341579627 : ZMod 397) (1 : ZMod 397)
      [false, true, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (1085278811751717849810933724922681421527633664505384728627 : ZMod 397) = 1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933724922681421527633664505384728627 : ZMod 397) (1 : ZMod 397)
      [false, true, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (3499654032767706191871649565877356811722677446328959924001924767086980093310031308907 : ZMod 397) = -1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649565877356811722677446328959924001924767086980093310031308907 : ZMod 397) (396 : ZMod 397)
      [false, true, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (3658389130608174847961514576350589686545067606904896923145258987653335808569819601707 : ZMod 397) = -1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514576350589686545067606904896923145258987653335808569819601707 : ZMod 397) (396 : ZMod 397)
      [false, true, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (5119053051731271487692045259865444626897880152467843689570569703857406860497031021707 : ZMod 397) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045259865444626897880152467843689570569703857406860497031021707 : ZMod 397) (1 : ZMod 397)
      [false, true, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (3237439654082724362503600675673641695091209894886678451515142859436697858275401193707 : ZMod 397) = 1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600675673641695091209894886678451515142859436697858275401193707 : ZMod 397) (1 : ZMod 397)
      [false, true, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (8821411118758186716126446517830685709228741261073814927005528464389648347247867858987 : ZMod 397) = -1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446517830685709228741261073814927005528464389648347247867858987 : ZMod 397) (396 : ZMod 397)
      [false, true, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (10296409048553221800776526092353934479241255872179062972389332272285610084079497739947 : ZMod 397) = -1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776526092353934479241255872179062972389332272285610084079497739947 : ZMod 397) (396 : ZMod 397)
      [false, true, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (4399691944099928122720727250282643662515256480460847081245481634791279002284811410507 : ZMod 397) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727250282643662515256480460847081245481634791279002284811410507 : ZMod 397) (396 : ZMod 397)
      [false, true, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (4521707740909404450060453159339413972730492168871792057726930439229768542302722037347 : ZMod 397) = -1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060453159339413972730492168871792057726930439229768542302722037347 : ZMod 397) (396 : ZMod 397)
      [false, true, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (4232226994967031463737981355240734476779853166980778420773543590193320565528630795307 : ZMod 397) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981355240734476779853166980778420773543590193320565528630795307 : ZMod 397) (1 : ZMod 397)
      [false, true, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (9081081768579095287016796041745955787106019776226511925432678886610118241019258143107 : ZMod 397) = 1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016796041745955787106019776226511925432678886610118241019258143107 : ZMod 397) (1 : ZMod 397)
      [false, true, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (6811075745522117256335676254383715122249394112572909435264846940108600774445008994347 : ZMod 397) = 1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676254383715122249394112572909435264846940108600774445008994347 : ZMod 397) (1 : ZMod 397)
      [false, true, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (3044406815247572311245084404389507530970339635167245469574644702026920576510589623747 : ZMod 397) = -1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084404389507530970339635167245469574644702026920576510589623747 : ZMod 397) (396 : ZMod 397)
      [false, true, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (9715242977131787389572119233063963536668951635480502498406851854566287388737100959907 : ZMod 397) = 1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572119233063963536668951635480502498406851854566287388737100959907 : ZMod 397) (1 : ZMod 397)
      [false, true, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (7165259507757065389910387593168276671853463667611678822222217767218517664902798617707 : ZMod 397) = -1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387593168276671853463667611678822222217767218517664902798617707 : ZMod 397) (396 : ZMod 397)
      [false, true, true, false, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (7625793126387131354579805743020224235381319570243241156833156601667164796940377367427 : ZMod 397) = 1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805743020224235381319570243241156833156601667164796940377367427 : ZMod 397) (1 : ZMod 397)
      [false, true, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 397) (13045633086201298870154989171835606808310696248247386103951093376947323807643601828907 : ZMod 397) = 1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154989171835606808310696248247386103951093376947323807643601828907 : ZMod 397) (1 : ZMod 397)
      [false, true, true, false, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem residue_nonzero_21 (i : Fin 22) :
    (retainedDatum 21).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum 21) (retainedEta 21) (retained_eta_coordinate 21)]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, Elkies28.K28R000.datum070] <;> decide

private theorem character_row_21 (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum 21).rationalPrime)
      ((retainedDatum 21).residueMap (eval (shortZ i))) =
        if retainedMatrix 21 i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime 409) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum 21) (retainedEta 21) (retained_eta_coordinate 21)]
  fin_cases i
  · change quadraticChar (ZMod 409) (163672461312259166643125251334470991506744103192717884809 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (163672461312259166643125251334470991506744103192717884809 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (221707153455362787238272567216373648902303135939699571209 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (221707153455362787238272567216373648902303135939699571209 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (278295657829462167818818520097039364061485697605243728729 : ZMod 409) = 1
    exact quadraticChar_eq_of_stagedPow (278295657829462167818818520097039364061485697605243728729 : ZMod 409) (1 : ZMod 409)
      [false, false, true, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (469970294355824300514692025251160858134697352607849755209 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (469970294355824300514692025251160858134697352607849755209 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (330496240279598846442185119291697999446588090583445388209 : ZMod 409) = 1
    exact quadraticChar_eq_of_stagedPow (330496240279598846442185119291697999446588090583445388209 : ZMod 409) (1 : ZMod 409)
      [false, false, true, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (1085278811751717849810933735272780294457164473457656771209 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (1085278811751717849810933735272780294457164473457656771209 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (3499654032767706191871649599833698350403742821901748336828418302817846558676696097969 : ZMod 409) = 1
    exact quadraticChar_eq_of_stagedPow (3499654032767706191871649599833698350403742821901748336828418302817846558676696097969 : ZMod 409) (1 : ZMod 409)
      [false, false, true, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (3658389130608174847961514612058783770862430797008756655767810619392828129955939555569 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (3658389130608174847961514612058783770862430797008756655767810619392828129955939555569 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (5119053051731271487692045309479618019592050344955226473201645200677878060652361335569 : ZMod 409) = 1
    exact quadraticChar_eq_of_stagedPow (5119053051731271487692045309479618019592050344955226473201645200677878060652361335569 : ZMod 409) (1 : ZMod 409)
      [false, false, true, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (3237439654082724362503600708426411101486787751165032433983843975814689132794278059569 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (3237439654082724362503600708426411101486787751165032433983843975814689132794278059569 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (8821411118758186716126446604796450580084442317125900455278212006592221125140257081329 : ZMod 409) = 1
    exact quadraticChar_eq_of_stagedPow (8821411118758186716126446604796450580084442317125900455278212006592221125140257081329 : ZMod 409) (1 : ZMod 409)
      [false, false, true, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (10296409048553221800776526193838746482597348867856331209363145665701948433857828641649 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (10296409048553221800776526193838746482597348867856331209363145665701948433857828641649 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (4399691944099928122720727293507082568964039517238277976537268317764805947448333465169 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (4399691944099928122720727293507082568964039517238277976537268317764805947448333465169 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (4521707740909404450060453203876295672821434989452337063955450295452511171243906407449 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (4521707740909404450060453203876295672821434989452337063955450295452511171243906407449 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (4232226994967031463737981396802945695538525399974912019284027539728487848134375926769 : ZMod 409) = 1
    exact quadraticChar_eq_of_stagedPow (4232226994967031463737981396802945695538525399974912019284027539728487848134375926769 : ZMod 409) (1 : ZMod 409)
      [false, false, true, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (9081081768579095287016796131229382383693381593514216183956828154140120273999618709369 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (9081081768579095287016796131229382383693381593514216183956828154140120273999618709369 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (6811075745522117256335676321960527501467879966472989171985345665564248087600385726449 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (6811075745522117256335676321960527501467879966472989171985345665564248087600385726449 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (3044406815247572311245084434178634344544868458351187523983809153328282884685052936249 : ZMod 409) = 1
    exact quadraticChar_eq_of_stagedPow (3044406815247572311245084434178634344544868458351187523983809153328282884685052936249 : ZMod 409) (1 : ZMod 409)
      [false, false, true, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (9715242977131787389572119328811594898103940752986120189610478029183446363797810314969 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (9715242977131787389572119328811594898103940752986120189610478029183446363797810314969 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (7165259507757065389910387664096292093890890273607021858299468100250978486278311227569 : ZMod 409) = 1
    exact quadraticChar_eq_of_stagedPow (7165259507757065389910387664096292093890890273607021858299468100250978486278311227569 : ZMod 409) (1 : ZMod 409)
      [false, false, true, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (7625793126387131354579805818323626406709198150635084145587962119356209810325413010809 : ZMod 409) = -1
    exact quadraticChar_eq_of_stagedPow (7625793126387131354579805818323626406709198150635084145587962119356209810325413010809 : ZMod 409) (408 : ZMod 409)
      [false, false, true, true, false, false, true, true] (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change quadraticChar (ZMod 409) (13045633086201298870154989300728593654057584148705040504405328990169928633585008937969 : ZMod 409) = 1
    exact quadraticChar_eq_of_stagedPow (13045633086201298870154989300728593654057584148705040504405328990169928633585008937969 : ZMod 409) (1 : ZMod 409)
      [false, false, true, true, false, false, true, true] (1) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem retained_residue_nonzero (j i : Fin 22) :
    (retainedDatum j).residueMap (eval (shortZ i)) ≠ 0 := by
  fin_cases j
  · exact residue_nonzero_0 i
  · exact residue_nonzero_1 i
  · exact residue_nonzero_2 i
  · exact residue_nonzero_3 i
  · exact residue_nonzero_4 i
  · exact residue_nonzero_5 i
  · exact residue_nonzero_6 i
  · exact residue_nonzero_7 i
  · exact residue_nonzero_8 i
  · exact residue_nonzero_9 i
  · exact residue_nonzero_10 i
  · exact residue_nonzero_11 i
  · exact residue_nonzero_12 i
  · exact residue_nonzero_13 i
  · exact residue_nonzero_14 i
  · exact residue_nonzero_15 i
  · exact residue_nonzero_16 i
  · exact residue_nonzero_17 i
  · exact residue_nonzero_18 i
  · exact residue_nonzero_19 i
  · exact residue_nonzero_20 i
  · exact residue_nonzero_21 i

theorem retained_character_values (j i : Fin 22) :
    quadraticChar (ZMod (retainedDatum j).rationalPrime)
      ((retainedDatum j).residueMap (eval (shortZ i))) =
        if retainedMatrix j i = 0 then 1 else -1 := by
  fin_cases j
  · exact character_row_0 i
  · exact character_row_1 i
  · exact character_row_2 i
  · exact character_row_3 i
  · exact character_row_4 i
  · exact character_row_5 i
  · exact character_row_6 i
  · exact character_row_7 i
  · exact character_row_8 i
  · exact character_row_9 i
  · exact character_row_10 i
  · exact character_row_11 i
  · exact character_row_12 i
  · exact character_row_13 i
  · exact character_row_14 i
  · exact character_row_15 i
  · exact character_row_16 i
  · exact character_row_17 i
  · exact character_row_18 i
  · exact character_row_19 i
  · exact character_row_20 i
  · exact character_row_21 i

theorem retained_four (j : Fin 22) : (retainedDatum j).rationalPrime % 4 = 1 := by
  fin_cases j <;> decide

theorem retained_character_inverse : retainedInverse * retainedMatrix = 1 := by decide

/-- The actual retained characters detect every nonempty signed shortZ product. -/
theorem retained_short_nonsquares : ∀ c : Fin 22 → ZMod 2, c ≠ 0 →
    ¬ IsSquare (binaryElement shortUnit c : K) ∧
      ¬ IsSquare (-(binaryElement shortUnit c : K)) :=
  nonsquares_of_character_inverse (fun i => eval (shortZ i)) shortUnit
    (fun _ => rfl) retainedDatum retained_four retainedMatrix retainedInverse
    retained_character_inverse retained_character_values

#print sig retainedRaw
#print axioms retainedRaw
#print sig retainedSlot
#print axioms retainedSlot
#print sig retainedDatum
#print axioms retainedDatum
#print sig retainedEta
#print axioms retainedEta
#print sig retainedMatrix
#print axioms retainedMatrix
#print sig retainedInverse
#print axioms retainedInverse
#print sig retained_keep
#print axioms retained_keep
#print sig retained_rawPrime
#print axioms retained_rawPrime
#print sig retained_ordinaryPrime
#print axioms retained_ordinaryPrime
#print sig retained_ordinaryClass
#print axioms retained_ordinaryClass
#print sig retained_eta_coordinate
#print axioms retained_eta_coordinate
#print sig retained_residue_nonzero
#print axioms retained_residue_nonzero
#print sig retained_character_values
#print axioms retained_character_values
#print sig retained_four
#print axioms retained_four
#print sig retained_character_inverse
#print axioms retained_character_inverse
#print sig retained_short_nonsquares
#print axioms retained_short_nonsquares
assert_axioms_only retainedRaw retainedSlot retainedDatum retainedEta retainedMatrix retainedInverse retained_keep retained_rawPrime retained_ordinaryPrime retained_ordinaryClass retained_eta_coordinate retained_residue_nonzero retained_character_values retained_four retained_character_inverse retained_short_nonsquares

end

end Elkies28.K28RetainedQuadratic
