import K28FourData.Columns
import K28FourData.Heavy1_00
import K28FourData.Heavy1_01
import K28FourData.Heavy1_02
import K28FourData.Heavy1_03
import K28FourData.Heavy1_04
import K28FourData.Heavy1_05
import K28FourData.Heavy1_06
import K28FourData.Heavy1_07
import K28FourData.Heavy1_08
import K28FourData.Heavy1_09
import K28FourData.Heavy1_10
import K28FourData.Heavy1_11
import K28Audit.AxiomCheck

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem p_direct_check_1_0 (hrows : RowsOK) :
    pieceOK 0 971 weights (fun i => rawEntry i 1) (rowsOf r1_0) (412930, 151489) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_0

private theorem p_direct_check_1_1 (hrows : RowsOK) :
    pieceOK 971 1936 weights (fun i => rawEntry i 1) (rowsOf r1_1) (801320, 223065) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_1

private theorem p_direct_check_1_2 (hrows : RowsOK) :
    pieceOK 1936 2925 weights (fun i => rawEntry i 1) (rowsOf r1_2) (509681, 512548) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_2

private theorem p_direct_check_1_3 (hrows : RowsOK) :
    pieceOK 2925 3907 weights (fun i => rawEntry i 1) (rowsOf r1_3) (1037406, 955444) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_3

private theorem p_direct_check_1_4 (hrows : RowsOK) :
    pieceOK 3907 4929 weights (fun i => rawEntry i 1) (rowsOf r1_4) (320680, 670746) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_4

private theorem p_direct_check_1_5 (hrows : RowsOK) :
    pieceOK 4929 5952 weights (fun i => rawEntry i 1) (rowsOf r1_5) (381757, 338191) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_5

private theorem p_direct_check_1_6 (hrows : RowsOK) :
    pieceOK 5952 7004 weights (fun i => rawEntry i 1) (rowsOf r1_6) (857737, 458680) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_6

private theorem p_direct_check_1_7 (hrows : RowsOK) :
    pieceOK 7004 8017 weights (fun i => rawEntry i 1) (rowsOf r1_7) (724816, 781729) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_7

private theorem p_direct_check_1_8 (hrows : RowsOK) :
    pieceOK 8017 9090 weights (fun i => rawEntry i 1) (rowsOf r1_8) (284234, 223890) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_8

private theorem p_direct_check_1_9 (hrows : RowsOK) :
    pieceOK 9090 10176 weights (fun i => rawEntry i 1) (rowsOf r1_9) (615601, 26186) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_9

private theorem p_direct_check_1_10 (hrows : RowsOK) :
    pieceOK 10176 11261 weights (fun i => rawEntry i 1) (rowsOf r1_10) (280063, 511067) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_10

private theorem p_direct_check_1_11 (hrows : RowsOK) :
    pieceOK 11261 12334 weights (fun i => rawEntry i 1) (rowsOf r1_11) (768425, 91887) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_11

private theorem p_direct_check_1_12 (hrows : RowsOK) :
    pieceOK 12334 13399 weights (fun i => rawEntry i 1) (rowsOf r1_12) (504027, 373020) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_12

private theorem p_direct_check_1_13 (hrows : RowsOK) :
    pieceOK 13399 14464 weights (fun i => rawEntry i 1) (rowsOf r1_13) (779811, 945237) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_13

private theorem p_direct_check_1_14 (hrows : RowsOK) :
    pieceOK 14464 15574 weights (fun i => rawEntry i 1) (rowsOf r1_14) (228070, 313993) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_14

private theorem p_direct_check_1_15 (hrows : RowsOK) :
    pieceOK 15574 16698 weights (fun i => rawEntry i 1) (rowsOf r1_15) (383319, 270024) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_15

private theorem p_direct_check_1_16 (hrows : RowsOK) :
    pieceOK 16698 17843 weights (fun i => rawEntry i 1) (rowsOf r1_16) (543335, 657761) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_16

private theorem p_direct_check_1_17 (hrows : RowsOK) :
    pieceOK 17843 18990 weights (fun i => rawEntry i 1) (rowsOf r1_17) (828557, 30463) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_17

private theorem p_direct_check_1_18 (hrows : RowsOK) :
    pieceOK 18990 20166 weights (fun i => rawEntry i 1) (rowsOf r1_18) (907121, 614579) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_18

private theorem p_direct_check_1_19 (hrows : RowsOK) :
    pieceOK 20166 21312 weights (fun i => rawEntry i 1) (rowsOf r1_19) (130375, 316582) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_19

private theorem p_direct_check_1_20 (hrows : RowsOK) :
    pieceOK 21312 22508 weights (fun i => rawEntry i 1) (rowsOf r1_20) (767485, 946970) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_20

private theorem p_direct_check_1_21 (hrows : RowsOK) :
    pieceOK 22508 23689 weights (fun i => rawEntry i 1) (rowsOf r1_21) (423942, 1334) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_21

private theorem p_direct_check_1_22 (hrows : RowsOK) :
    pieceOK 23689 24877 weights (fun i => rawEntry i 1) (rowsOf r1_22) (591493, 595069) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_22

private theorem p_direct_check_1_23 (hrows : RowsOK) :
    pieceOK 24877 26039 weights (fun i => rawEntry i 1) (rowsOf r1_23) (586984, 689280) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_23

private theorem p_direct_check_1_24 (hrows : RowsOK) :
    pieceOK 26039 27228 weights (fun i => rawEntry i 1) (rowsOf r1_24) (40410, 483393) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_24

private theorem p_direct_check_1_25 (hrows : RowsOK) :
    pieceOK 27228 28458 weights (fun i => rawEntry i 1) (rowsOf r1_25) (100467, 554345) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_25

private theorem p_direct_check_1_26 (hrows : RowsOK) :
    pieceOK 28458 29637 weights (fun i => rawEntry i 1) (rowsOf r1_26) (458789, 861190) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_26

private theorem p_direct_check_1_27 (hrows : RowsOK) :
    pieceOK 29637 30894 weights (fun i => rawEntry i 1) (rowsOf r1_27) (977598, 991002) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_27

private theorem p_direct_check_1_28 (hrows : RowsOK) :
    pieceOK 30894 32174 weights (fun i => rawEntry i 1) (rowsOf r1_28) (986876, 497208) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_28

private theorem p_direct_check_1_29 (hrows : RowsOK) :
    pieceOK 32174 33471 weights (fun i => rawEntry i 1) (rowsOf r1_29) (928017, 120911) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_29

private theorem p_direct_check_1_30 (hrows : RowsOK) :
    pieceOK 33471 34707 weights (fun i => rawEntry i 1) (rowsOf r1_30) (82589, 832277) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_30

private theorem p_direct_check_1_31 (hrows : RowsOK) :
    pieceOK 34707 35993 weights (fun i => rawEntry i 1) (rowsOf r1_31) (67029, 256092) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_31

private theorem p_direct_check_1_32 (hrows : RowsOK) :
    pieceOK 35993 37243 weights (fun i => rawEntry i 1) (rowsOf r1_32) (587977, 162988) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_32

private theorem p_direct_check_1_33 (hrows : RowsOK) :
    pieceOK 37243 38511 weights (fun i => rawEntry i 1) (rowsOf r1_33) (262215, 577805) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_33

private theorem p_direct_check_1_34 (hrows : RowsOK) :
    pieceOK 38511 39811 weights (fun i => rawEntry i 1) (rowsOf r1_34) (485858, 275975) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_34

private theorem p_direct_check_1_35 (hrows : RowsOK) :
    pieceOK 39811 41168 weights (fun i => rawEntry i 1) (rowsOf r1_35) (191735, 995062) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_35

private theorem p_direct_check_1_36 (hrows : RowsOK) :
    pieceOK 41168 42427 weights (fun i => rawEntry i 1) (rowsOf r1_36) (73476, 19257) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_36

private theorem p_direct_check_1_37 (hrows : RowsOK) :
    pieceOK 42427 43709 weights (fun i => rawEntry i 1) (rowsOf r1_37) (389289, 1002797) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_37

private theorem p_direct_check_1_38 (hrows : RowsOK) :
    pieceOK 43709 45097 weights (fun i => rawEntry i 1) (rowsOf r1_38) (996982, 743514) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_38

private theorem p_direct_check_1_39 (hrows : RowsOK) :
    pieceOK 45097 46431 weights (fun i => rawEntry i 1) (rowsOf r1_39) (321229, 38541) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_39

private theorem p_direct_check_1_40 (hrows : RowsOK) :
    pieceOK 46431 47790 weights (fun i => rawEntry i 1) (rowsOf r1_40) (80535, 343225) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_40

private theorem p_direct_check_1_41 (hrows : RowsOK) :
    pieceOK 47790 49151 weights (fun i => rawEntry i 1) (rowsOf r1_41) (327713, 968471) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_41

private theorem p_direct_check_1_42 (hrows : RowsOK) :
    pieceOK 49151 50495 weights (fun i => rawEntry i 1) (rowsOf r1_42) (815101, 779156) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_42

private theorem p_direct_check_1_43 (hrows : RowsOK) :
    pieceOK 50495 51881 weights (fun i => rawEntry i 1) (rowsOf r1_43) (391777, 451003) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_43

private theorem p_direct_check_1_44 (hrows : RowsOK) :
    pieceOK 51881 53230 weights (fun i => rawEntry i 1) (rowsOf r1_44) (432363, 218363) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_44

private theorem p_direct_check_1_45 (hrows : RowsOK) :
    pieceOK 53230 54659 weights (fun i => rawEntry i 1) (rowsOf r1_45) (512631, 205020) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_45

private theorem p_direct_check_1_46 (hrows : RowsOK) :
    pieceOK 54659 56023 weights (fun i => rawEntry i 1) (rowsOf r1_46) (733673, 298227) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_46

private theorem p_direct_check_1_47 (hrows : RowsOK) :
    pieceOK 56023 57473 weights (fun i => rawEntry i 1) (rowsOf r1_47) (609059, 815565) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_47

private theorem p_direct_check_1_48 (hrows : RowsOK) :
    pieceOK 57473 58920 weights (fun i => rawEntry i 1) (rowsOf r1_48) (501821, 404164) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_48

private theorem p_direct_check_1_49 (hrows : RowsOK) :
    pieceOK 58920 60350 weights (fun i => rawEntry i 1) (rowsOf r1_49) (628921, 817892) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_49

private theorem p_direct_check_1_50 (hrows : RowsOK) :
    pieceOK 60350 61779 weights (fun i => rawEntry i 1) (rowsOf r1_50) (654957, 944021) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_50

private theorem p_direct_check_1_51 (hrows : RowsOK) :
    pieceOK 61779 63248 weights (fun i => rawEntry i 1) (rowsOf r1_51) (640206, 716371) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_51

private theorem p_direct_check_1_52 (hrows : RowsOK) :
    pieceOK 63248 64710 weights (fun i => rawEntry i 1) (rowsOf r1_52) (176330, 48422) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_52

private theorem p_direct_check_1_53 (hrows : RowsOK) :
    pieceOK 64710 66222 weights (fun i => rawEntry i 1) (rowsOf r1_53) (1010991, 645647) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_53

private theorem p_direct_check_1_54 (hrows : RowsOK) :
    pieceOK 66222 67690 weights (fun i => rawEntry i 1) (rowsOf r1_54) (247272, 148416) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_54

private theorem p_direct_check_1_55 (hrows : RowsOK) :
    pieceOK 67690 69253 weights (fun i => rawEntry i 1) (rowsOf r1_55) (935734, 547989) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_55

private theorem p_direct_check_1_56 (hrows : RowsOK) :
    pieceOK 69253 70790 weights (fun i => rawEntry i 1) (rowsOf r1_56) (51294, 843379) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_56

private theorem p_direct_check_1_57 (hrows : RowsOK) :
    pieceOK 70790 72258 weights (fun i => rawEntry i 1) (rowsOf r1_57) (926339, 246711) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_57

private theorem p_direct_check_1_58 (hrows : RowsOK) :
    pieceOK 72258 73788 weights (fun i => rawEntry i 1) (rowsOf r1_58) (75188, 660114) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_58

private theorem p_direct_check_1_59 (hrows : RowsOK) :
    pieceOK 73788 75352 weights (fun i => rawEntry i 1) (rowsOf r1_59) (269093, 407944) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_59

private theorem p_direct_check_1_60 (hrows : RowsOK) :
    pieceOK 75352 76848 weights (fun i => rawEntry i 1) (rowsOf r1_60) (19914, 132104) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_60

private theorem p_direct_check_1_61 (hrows : RowsOK) :
    pieceOK 76848 78355 weights (fun i => rawEntry i 1) (rowsOf r1_61) (453946, 769633) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_61

private theorem p_direct_check_1_62 (hrows : RowsOK) :
    pieceOK 78355 79931 weights (fun i => rawEntry i 1) (rowsOf r1_62) (652186, 1025293) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_62

private theorem p_direct_check_1_63 (hrows : RowsOK) :
    pieceOK 79931 81429 weights (fun i => rawEntry i 1) (rowsOf r1_63) (206318, 395604) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_63

private theorem p_direct_check_1_64 (hrows : RowsOK) :
    pieceOK 81429 83067 weights (fun i => rawEntry i 1) (rowsOf r1_64) (327412, 70616) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_64

private theorem p_direct_check_1_65 (hrows : RowsOK) :
    pieceOK 83067 84622 weights (fun i => rawEntry i 1) (rowsOf r1_65) (334857, 1005110) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_65

private theorem p_direct_check_1_66 (hrows : RowsOK) :
    pieceOK 84622 86249 weights (fun i => rawEntry i 1) (rowsOf r1_66) (626758, 743417) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_66

private theorem p_direct_check_1_67 (hrows : RowsOK) :
    pieceOK 86249 87845 weights (fun i => rawEntry i 1) (rowsOf r1_67) (954926, 672392) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_67

private theorem p_direct_check_1_68 (hrows : RowsOK) :
    pieceOK 87845 89386 weights (fun i => rawEntry i 1) (rowsOf r1_68) (952598, 971616) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_68

private theorem p_direct_check_1_69 (hrows : RowsOK) :
    pieceOK 89386 90999 weights (fun i => rawEntry i 1) (rowsOf r1_69) (553943, 734880) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_69

private theorem p_direct_check_1_70 (hrows : RowsOK) :
    pieceOK 90999 92650 weights (fun i => rawEntry i 1) (rowsOf r1_70) (769575, 697987) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_70

private theorem p_direct_check_1_71 (hrows : RowsOK) :
    pieceOK 92650 94240 weights (fun i => rawEntry i 1) (rowsOf r1_71) (748662, 630228) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_71

private theorem p_direct_check_1_72 (hrows : RowsOK) :
    pieceOK 94240 95893 weights (fun i => rawEntry i 1) (rowsOf r1_72) (893571, 661229) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_72

private theorem p_direct_check_1_73 (hrows : RowsOK) :
    pieceOK 95893 97610 weights (fun i => rawEntry i 1) (rowsOf r1_73) (669878, 265278) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_73

private theorem p_direct_check_1_74 (hrows : RowsOK) :
    pieceOK 97610 99273 weights (fun i => rawEntry i 1) (rowsOf r1_74) (899131, 820691) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_74

private theorem p_direct_check_1_75 (hrows : RowsOK) :
    pieceOK 99273 101002 weights (fun i => rawEntry i 1) (rowsOf r1_75) (396523, 586144) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_75

private theorem p_direct_check_1_76 (hrows : RowsOK) :
    pieceOK 101002 102682 weights (fun i => rawEntry i 1) (rowsOf r1_76) (193013, 656982) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_76

private theorem p_direct_check_1_77 (hrows : RowsOK) :
    pieceOK 102682 104395 weights (fun i => rawEntry i 1) (rowsOf r1_77) (1004295, 475691) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_77

private theorem p_direct_check_1_78 (hrows : RowsOK) :
    pieceOK 104395 106127 weights (fun i => rawEntry i 1) (rowsOf r1_78) (982770, 933014) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_78

private theorem p_direct_check_1_79 (hrows : RowsOK) :
    pieceOK 106127 107889 weights (fun i => rawEntry i 1) (rowsOf r1_79) (134778, 462134) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_79

private theorem p_direct_check_1_80 (hrows : RowsOK) :
    pieceOK 107889 109673 weights (fun i => rawEntry i 1) (rowsOf r1_80) (963011, 916139) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_80

private theorem p_direct_check_1_81 (hrows : RowsOK) :
    pieceOK 109673 111339 weights (fun i => rawEntry i 1) (rowsOf r1_81) (256988, 685656) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_81

private theorem p_direct_check_1_82 (hrows : RowsOK) :
    pieceOK 111339 113108 weights (fun i => rawEntry i 1) (rowsOf r1_82) (714444, 1023880) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_82

private theorem p_direct_check_1_83 (hrows : RowsOK) :
    pieceOK 113108 114818 weights (fun i => rawEntry i 1) (rowsOf r1_83) (119569, 566962) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_83

private theorem p_direct_check_1_84 (hrows : RowsOK) :
    pieceOK 114818 116590 weights (fun i => rawEntry i 1) (rowsOf r1_84) (73900, 1003502) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_84

private theorem p_direct_check_1_85 (hrows : RowsOK) :
    pieceOK 116590 118445 weights (fun i => rawEntry i 1) (rowsOf r1_85) (850793, 247690) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_85

private theorem p_direct_check_1_86 (hrows : RowsOK) :
    pieceOK 118445 120219 weights (fun i => rawEntry i 1) (rowsOf r1_86) (470712, 876323) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_86

private theorem p_direct_check_1_87 (hrows : RowsOK) :
    pieceOK 120219 121998 weights (fun i => rawEntry i 1) (rowsOf r1_87) (27095, 907588) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_87

private theorem p_direct_check_1_88 (hrows : RowsOK) :
    pieceOK 121998 123803 weights (fun i => rawEntry i 1) (rowsOf r1_88) (301408, 432178) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_88

private theorem p_direct_check_1_89 (hrows : RowsOK) :
    pieceOK 123803 125718 weights (fun i => rawEntry i 1) (rowsOf r1_89) (304806, 575439) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_89

private theorem p_direct_check_1_90 (hrows : RowsOK) :
    pieceOK 125718 127556 weights (fun i => rawEntry i 1) (rowsOf r1_90) (833792, 155806) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_90

private theorem p_direct_check_1_91 (hrows : RowsOK) :
    pieceOK 127556 129368 weights (fun i => rawEntry i 1) (rowsOf r1_91) (1020481, 725771) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_91

private theorem p_direct_check_1_92 (hrows : RowsOK) :
    pieceOK 129368 131307 weights (fun i => rawEntry i 1) (rowsOf r1_92) (1015333, 524560) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_92

private theorem p_direct_check_1_93 (hrows : RowsOK) :
    pieceOK 131307 133171 weights (fun i => rawEntry i 1) (rowsOf r1_93) (443714, 936003) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_93

private theorem p_direct_check_1_94 (hrows : RowsOK) :
    pieceOK 133171 149155 weights (fun i => rawEntry i 1) (rowsOf r1_94) (710343, 1004284) 193 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_1_94

private theorem combine_1_0 (hrows : RowsOK) :
    pieceOK 0 1936 weights (fun i => rawEntry i 1) (rowsOf (r1_0 ++ r1_1)) (685866, 336024) 1408 = true :=
  pieceOK_join_map (start := 0) (mid := 971) (stop := 1936)
    (f := rowOf) (rs := r1_0) (ss := r1_1)
    (a := (412930, 151489)) (b := (801320, 223065)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_0 hrows) (p_direct_check_1_1 hrows)

private theorem combine_1_1 (hrows : RowsOK) :
    pieceOK 2925 4929 weights (fun i => rawEntry i 1) (rowsOf (r1_3 ++ r1_4)) (733430, 27686) 1408 = true :=
  pieceOK_join_map (start := 2925) (mid := 3907) (stop := 4929)
    (f := rowOf) (rs := r1_3) (ss := r1_4)
    (a := (1037406, 955444)) (b := (320680, 670746)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_3 hrows) (p_direct_check_1_4 hrows)

private theorem combine_1_2 (hrows : RowsOK) :
    pieceOK 1936 4929 weights (fun i => rawEntry i 1) (rowsOf (r1_2 ++ (r1_3 ++ r1_4))) (849415, 311026) 2112 = true :=
  pieceOK_join_map (start := 1936) (mid := 2925) (stop := 4929)
    (f := rowOf) (rs := r1_2) (ss := (r1_3 ++ r1_4))
    (a := (509681, 512548)) (b := (733430, 27686)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_2 hrows) (combine_1_1 hrows)

private theorem combine_1_3 (hrows : RowsOK) :
    pieceOK 0 4929 weights (fun i => rawEntry i 1) (rowsOf ((r1_0 ++ r1_1) ++ (r1_2 ++ (r1_3 ++ r1_4)))) (426285, 649320) 3520 = true :=
  pieceOK_join_map (start := 0) (mid := 1936) (stop := 4929)
    (f := rowOf) (rs := (r1_0 ++ r1_1)) (ss := (r1_2 ++ (r1_3 ++ r1_4)))
    (a := (685866, 336024)) (b := (849415, 311026)) (k := 1408) (l := 2112)
    (by decide) (by decide) (combine_1_0 hrows) (combine_1_2 hrows)

private theorem combine_1_4 (hrows : RowsOK) :
    pieceOK 5952 8017 weights (fun i => rawEntry i 1) (rowsOf (r1_6 ++ r1_7)) (399833, 267289) 1408 = true :=
  pieceOK_join_map (start := 5952) (mid := 7004) (stop := 8017)
    (f := rowOf) (rs := r1_6) (ss := r1_7)
    (a := (857737, 458680)) (b := (724816, 781729)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_6 hrows) (p_direct_check_1_7 hrows)

private theorem combine_1_5 (hrows : RowsOK) :
    pieceOK 4929 8017 weights (fun i => rawEntry i 1) (rowsOf (r1_5 ++ (r1_6 ++ r1_7))) (248548, 338959) 2112 = true :=
  pieceOK_join_map (start := 4929) (mid := 5952) (stop := 8017)
    (f := rowOf) (rs := r1_5) (ss := (r1_6 ++ r1_7))
    (a := (381757, 338191)) (b := (399833, 267289)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_5 hrows) (combine_1_4 hrows)

private theorem combine_1_6 (hrows : RowsOK) :
    pieceOK 9090 11261 weights (fun i => rawEntry i 1) (rowsOf (r1_9 ++ r1_10)) (860494, 519840) 1408 = true :=
  pieceOK_join_map (start := 9090) (mid := 10176) (stop := 11261)
    (f := rowOf) (rs := r1_9) (ss := r1_10)
    (a := (615601, 26186)) (b := (280063, 511067)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_9 hrows) (p_direct_check_1_10 hrows)

private theorem combine_1_7 (hrows : RowsOK) :
    pieceOK 8017 11261 weights (fun i => rawEntry i 1) (rowsOf (r1_8 ++ (r1_9 ++ r1_10))) (620292, 33912) 2112 = true :=
  pieceOK_join_map (start := 8017) (mid := 9090) (stop := 11261)
    (f := rowOf) (rs := r1_8) (ss := (r1_9 ++ r1_10))
    (a := (284234, 223890)) (b := (860494, 519840)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_8 hrows) (combine_1_6 hrows)

private theorem combine_1_8 (hrows : RowsOK) :
    pieceOK 4929 11261 weights (fun i => rawEntry i 1) (rowsOf ((r1_5 ++ (r1_6 ++ r1_7)) ++ (r1_8 ++ (r1_9 ++ r1_10)))) (703968, 322163) 4224 = true :=
  pieceOK_join_map (start := 4929) (mid := 8017) (stop := 11261)
    (f := rowOf) (rs := (r1_5 ++ (r1_6 ++ r1_7))) (ss := (r1_8 ++ (r1_9 ++ r1_10)))
    (a := (248548, 338959)) (b := (620292, 33912)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_5 hrows) (combine_1_7 hrows)

private theorem combine_1_9 (hrows : RowsOK) :
    pieceOK 0 11261 weights (fun i => rawEntry i 1) (rowsOf (((r1_0 ++ r1_1) ++ (r1_2 ++ (r1_3 ++ r1_4))) ++ ((r1_5 ++ (r1_6 ++ r1_7)) ++ (r1_8 ++ (r1_9 ++ r1_10))))) (801997, 1016635) 7744 = true :=
  pieceOK_join_map (start := 0) (mid := 4929) (stop := 11261)
    (f := rowOf) (rs := ((r1_0 ++ r1_1) ++ (r1_2 ++ (r1_3 ++ r1_4)))) (ss := ((r1_5 ++ (r1_6 ++ r1_7)) ++ (r1_8 ++ (r1_9 ++ r1_10))))
    (a := (426285, 649320)) (b := (703968, 322163)) (k := 3520) (l := 4224)
    (by decide) (by decide) (combine_1_3 hrows) (combine_1_8 hrows)

private theorem combine_1_10 (hrows : RowsOK) :
    pieceOK 12334 14464 weights (fun i => rawEntry i 1) (rowsOf (r1_12 ++ r1_13)) (808696, 556362) 1408 = true :=
  pieceOK_join_map (start := 12334) (mid := 13399) (stop := 14464)
    (f := rowOf) (rs := r1_12) (ss := r1_13)
    (a := (504027, 373020)) (b := (779811, 945237)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_12 hrows) (p_direct_check_1_13 hrows)

private theorem combine_1_11 (hrows : RowsOK) :
    pieceOK 11261 14464 weights (fun i => rawEntry i 1) (rowsOf (r1_11 ++ (r1_12 ++ r1_13))) (520017, 68365) 2112 = true :=
  pieceOK_join_map (start := 11261) (mid := 12334) (stop := 14464)
    (f := rowOf) (rs := r1_11) (ss := (r1_12 ++ r1_13))
    (a := (768425, 91887)) (b := (808696, 556362)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_11 hrows) (combine_1_10 hrows)

private theorem combine_1_12 (hrows : RowsOK) :
    pieceOK 15574 17843 weights (fun i => rawEntry i 1) (rowsOf (r1_15 ++ r1_16)) (889648, 942062) 1408 = true :=
  pieceOK_join_map (start := 15574) (mid := 16698) (stop := 17843)
    (f := rowOf) (rs := r1_15) (ss := r1_16)
    (a := (383319, 270024)) (b := (543335, 657761)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_15 hrows) (p_direct_check_1_16 hrows)

private theorem combine_1_13 (hrows : RowsOK) :
    pieceOK 14464 17843 weights (fun i => rawEntry i 1) (rowsOf (r1_14 ++ (r1_15 ++ r1_16))) (977366, 755527) 2112 = true :=
  pieceOK_join_map (start := 14464) (mid := 15574) (stop := 17843)
    (f := rowOf) (rs := r1_14) (ss := (r1_15 ++ r1_16))
    (a := (228070, 313993)) (b := (889648, 942062)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_14 hrows) (combine_1_12 hrows)

private theorem combine_1_14 (hrows : RowsOK) :
    pieceOK 11261 17843 weights (fun i => rawEntry i 1) (rowsOf ((r1_11 ++ (r1_12 ++ r1_13)) ++ (r1_14 ++ (r1_15 ++ r1_16)))) (591495, 812314) 4224 = true :=
  pieceOK_join_map (start := 11261) (mid := 14464) (stop := 17843)
    (f := rowOf) (rs := (r1_11 ++ (r1_12 ++ r1_13))) (ss := (r1_14 ++ (r1_15 ++ r1_16)))
    (a := (520017, 68365)) (b := (977366, 755527)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_11 hrows) (combine_1_13 hrows)

private theorem combine_1_15 (hrows : RowsOK) :
    pieceOK 18990 21312 weights (fun i => rawEntry i 1) (rowsOf (r1_18 ++ r1_19)) (797238, 811348) 1408 = true :=
  pieceOK_join_map (start := 18990) (mid := 20166) (stop := 21312)
    (f := rowOf) (rs := r1_18) (ss := r1_19)
    (a := (907121, 614579)) (b := (130375, 316582)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_18 hrows) (p_direct_check_1_19 hrows)

private theorem combine_1_16 (hrows : RowsOK) :
    pieceOK 17843 21312 weights (fun i => rawEntry i 1) (rowsOf (r1_17 ++ (r1_18 ++ r1_19))) (36539, 14255) 2112 = true :=
  pieceOK_join_map (start := 17843) (mid := 18990) (stop := 21312)
    (f := rowOf) (rs := r1_17) (ss := (r1_18 ++ r1_19))
    (a := (828557, 30463)) (b := (797238, 811348)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_17 hrows) (combine_1_15 hrows)

private theorem combine_1_17 (hrows : RowsOK) :
    pieceOK 22508 24877 weights (fun i => rawEntry i 1) (rowsOf (r1_21 ++ r1_22)) (1015427, 594255) 1408 = true :=
  pieceOK_join_map (start := 22508) (mid := 23689) (stop := 24877)
    (f := rowOf) (rs := r1_21) (ss := r1_22)
    (a := (423942, 1334)) (b := (591493, 595069)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_21 hrows) (p_direct_check_1_22 hrows)

private theorem combine_1_18 (hrows : RowsOK) :
    pieceOK 21312 24877 weights (fun i => rawEntry i 1) (rowsOf (r1_20 ++ (r1_21 ++ r1_22))) (314238, 808660) 2112 = true :=
  pieceOK_join_map (start := 21312) (mid := 22508) (stop := 24877)
    (f := rowOf) (rs := r1_20) (ss := (r1_21 ++ r1_22))
    (a := (767485, 946970)) (b := (1015427, 594255)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_20 hrows) (combine_1_17 hrows)

private theorem combine_1_19 (hrows : RowsOK) :
    pieceOK 17843 24877 weights (fun i => rawEntry i 1) (rowsOf ((r1_17 ++ (r1_18 ++ r1_19)) ++ (r1_20 ++ (r1_21 ++ r1_22)))) (280005, 846657) 4224 = true :=
  pieceOK_join_map (start := 17843) (mid := 21312) (stop := 24877)
    (f := rowOf) (rs := (r1_17 ++ (r1_18 ++ r1_19))) (ss := (r1_20 ++ (r1_21 ++ r1_22)))
    (a := (36539, 14255)) (b := (314238, 808660)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_16 hrows) (combine_1_18 hrows)

private theorem combine_1_20 (hrows : RowsOK) :
    pieceOK 11261 24877 weights (fun i => rawEntry i 1) (rowsOf (((r1_11 ++ (r1_12 ++ r1_13)) ++ (r1_14 ++ (r1_15 ++ r1_16))) ++ ((r1_17 ++ (r1_18 ++ r1_19)) ++ (r1_20 ++ (r1_21 ++ r1_22))))) (869186, 35550) 8448 = true :=
  pieceOK_join_map (start := 11261) (mid := 17843) (stop := 24877)
    (f := rowOf) (rs := ((r1_11 ++ (r1_12 ++ r1_13)) ++ (r1_14 ++ (r1_15 ++ r1_16)))) (ss := ((r1_17 ++ (r1_18 ++ r1_19)) ++ (r1_20 ++ (r1_21 ++ r1_22))))
    (a := (591495, 812314)) (b := (280005, 846657)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_1_14 hrows) (combine_1_19 hrows)

private theorem combine_1_21 (hrows : RowsOK) :
    pieceOK 0 24877 weights (fun i => rawEntry i 1) (rowsOf ((((r1_0 ++ r1_1) ++ (r1_2 ++ (r1_3 ++ r1_4))) ++ ((r1_5 ++ (r1_6 ++ r1_7)) ++ (r1_8 ++ (r1_9 ++ r1_10)))) ++ (((r1_11 ++ (r1_12 ++ r1_13)) ++ (r1_14 ++ (r1_15 ++ r1_16))) ++ ((r1_17 ++ (r1_18 ++ r1_19)) ++ (r1_20 ++ (r1_21 ++ r1_22)))))) (98191, 199077) 16192 = true :=
  pieceOK_join_map (start := 0) (mid := 11261) (stop := 24877)
    (f := rowOf) (rs := (((r1_0 ++ r1_1) ++ (r1_2 ++ (r1_3 ++ r1_4))) ++ ((r1_5 ++ (r1_6 ++ r1_7)) ++ (r1_8 ++ (r1_9 ++ r1_10))))) (ss := (((r1_11 ++ (r1_12 ++ r1_13)) ++ (r1_14 ++ (r1_15 ++ r1_16))) ++ ((r1_17 ++ (r1_18 ++ r1_19)) ++ (r1_20 ++ (r1_21 ++ r1_22)))))
    (a := (801997, 1016635)) (b := (869186, 35550)) (k := 7744) (l := 8448)
    (by decide) (by decide) (combine_1_9 hrows) (combine_1_20 hrows)

private theorem combine_1_22 (hrows : RowsOK) :
    pieceOK 26039 28458 weights (fun i => rawEntry i 1) (rowsOf (r1_24 ++ r1_25)) (71081, 1023354) 1408 = true :=
  pieceOK_join_map (start := 26039) (mid := 27228) (stop := 28458)
    (f := rowOf) (rs := r1_24) (ss := r1_25)
    (a := (40410, 483393)) (b := (100467, 554345)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_24 hrows) (p_direct_check_1_25 hrows)

private theorem combine_1_23 (hrows : RowsOK) :
    pieceOK 24877 28458 weights (fun i => rawEntry i 1) (rowsOf (r1_23 ++ (r1_24 ++ r1_25))) (647489, 331090) 2112 = true :=
  pieceOK_join_map (start := 24877) (mid := 26039) (stop := 28458)
    (f := rowOf) (rs := r1_23) (ss := (r1_24 ++ r1_25))
    (a := (586984, 689280)) (b := (71081, 1023354)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_23 hrows) (combine_1_22 hrows)

private theorem combine_1_24 (hrows : RowsOK) :
    pieceOK 29637 32174 weights (fun i => rawEntry i 1) (rowsOf (r1_27 ++ r1_28)) (123970, 426910) 1408 = true :=
  pieceOK_join_map (start := 29637) (mid := 30894) (stop := 32174)
    (f := rowOf) (rs := r1_27) (ss := r1_28)
    (a := (977598, 991002)) (b := (986876, 497208)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_27 hrows) (p_direct_check_1_28 hrows)

private theorem combine_1_25 (hrows : RowsOK) :
    pieceOK 28458 32174 weights (fun i => rawEntry i 1) (rowsOf (r1_26 ++ (r1_27 ++ r1_28))) (451687, 698264) 2112 = true :=
  pieceOK_join_map (start := 28458) (mid := 29637) (stop := 32174)
    (f := rowOf) (rs := r1_26) (ss := (r1_27 ++ r1_28))
    (a := (458789, 861190)) (b := (123970, 426910)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_26 hrows) (combine_1_24 hrows)

private theorem combine_1_26 (hrows : RowsOK) :
    pieceOK 24877 32174 weights (fun i => rawEntry i 1) (rowsOf ((r1_23 ++ (r1_24 ++ r1_25)) ++ (r1_26 ++ (r1_27 ++ r1_28)))) (984358, 1002123) 4224 = true :=
  pieceOK_join_map (start := 24877) (mid := 28458) (stop := 32174)
    (f := rowOf) (rs := (r1_23 ++ (r1_24 ++ r1_25))) (ss := (r1_26 ++ (r1_27 ++ r1_28)))
    (a := (647489, 331090)) (b := (451687, 698264)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_23 hrows) (combine_1_25 hrows)

private theorem combine_1_27 (hrows : RowsOK) :
    pieceOK 33471 35993 weights (fun i => rawEntry i 1) (rowsOf (r1_30 ++ r1_31)) (18248, 941020) 1408 = true :=
  pieceOK_join_map (start := 33471) (mid := 34707) (stop := 35993)
    (f := rowOf) (rs := r1_30) (ss := r1_31)
    (a := (82589, 832277)) (b := (67029, 256092)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_30 hrows) (p_direct_check_1_31 hrows)

private theorem combine_1_28 (hrows : RowsOK) :
    pieceOK 32174 35993 weights (fun i => rawEntry i 1) (rowsOf (r1_29 ++ (r1_30 ++ r1_31))) (945753, 1016467) 2112 = true :=
  pieceOK_join_map (start := 32174) (mid := 33471) (stop := 35993)
    (f := rowOf) (rs := r1_29) (ss := (r1_30 ++ r1_31))
    (a := (928017, 120911)) (b := (18248, 941020)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_29 hrows) (combine_1_27 hrows)

private theorem combine_1_29 (hrows : RowsOK) :
    pieceOK 37243 39811 weights (fun i => rawEntry i 1) (rowsOf (r1_33 ++ r1_34)) (223653, 583496) 1408 = true :=
  pieceOK_join_map (start := 37243) (mid := 38511) (stop := 39811)
    (f := rowOf) (rs := r1_33) (ss := r1_34)
    (a := (262215, 577805)) (b := (485858, 275975)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_33 hrows) (p_direct_check_1_34 hrows)

private theorem combine_1_30 (hrows : RowsOK) :
    pieceOK 35993 39811 weights (fun i => rawEntry i 1) (rowsOf (r1_32 ++ (r1_33 ++ r1_34))) (758124, 717669) 2112 = true :=
  pieceOK_join_map (start := 35993) (mid := 37243) (stop := 39811)
    (f := rowOf) (rs := r1_32) (ss := (r1_33 ++ r1_34))
    (a := (587977, 162988)) (b := (223653, 583496)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_32 hrows) (combine_1_29 hrows)

private theorem combine_1_31 (hrows : RowsOK) :
    pieceOK 32174 39811 weights (fun i => rawEntry i 1) (rowsOf ((r1_29 ++ (r1_30 ++ r1_31)) ++ (r1_32 ++ (r1_33 ++ r1_34)))) (393013, 1012158) 4224 = true :=
  pieceOK_join_map (start := 32174) (mid := 35993) (stop := 39811)
    (f := rowOf) (rs := (r1_29 ++ (r1_30 ++ r1_31))) (ss := (r1_32 ++ (r1_33 ++ r1_34)))
    (a := (945753, 1016467)) (b := (758124, 717669)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_28 hrows) (combine_1_30 hrows)

private theorem combine_1_32 (hrows : RowsOK) :
    pieceOK 24877 39811 weights (fun i => rawEntry i 1) (rowsOf (((r1_23 ++ (r1_24 ++ r1_25)) ++ (r1_26 ++ (r1_27 ++ r1_28))) ++ ((r1_29 ++ (r1_30 ++ r1_31)) ++ (r1_32 ++ (r1_33 ++ r1_34))))) (719379, 343569) 8448 = true :=
  pieceOK_join_map (start := 24877) (mid := 32174) (stop := 39811)
    (f := rowOf) (rs := ((r1_23 ++ (r1_24 ++ r1_25)) ++ (r1_26 ++ (r1_27 ++ r1_28)))) (ss := ((r1_29 ++ (r1_30 ++ r1_31)) ++ (r1_32 ++ (r1_33 ++ r1_34))))
    (a := (984358, 1002123)) (b := (393013, 1012158)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_1_26 hrows) (combine_1_31 hrows)

private theorem combine_1_33 (hrows : RowsOK) :
    pieceOK 41168 43709 weights (fun i => rawEntry i 1) (rowsOf (r1_36 ++ r1_37)) (323501, 923156) 1408 = true :=
  pieceOK_join_map (start := 41168) (mid := 42427) (stop := 43709)
    (f := rowOf) (rs := r1_36) (ss := r1_37)
    (a := (73476, 19257)) (b := (389289, 1002797)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_36 hrows) (p_direct_check_1_37 hrows)

private theorem combine_1_34 (hrows : RowsOK) :
    pieceOK 39811 43709 weights (fun i => rawEntry i 1) (rowsOf (r1_35 ++ (r1_36 ++ r1_37))) (394074, 119879) 2112 = true :=
  pieceOK_join_map (start := 39811) (mid := 41168) (stop := 43709)
    (f := rowOf) (rs := r1_35) (ss := (r1_36 ++ r1_37))
    (a := (191735, 995062)) (b := (323501, 923156)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_35 hrows) (combine_1_33 hrows)

private theorem combine_1_35 (hrows : RowsOK) :
    pieceOK 45097 47790 weights (fun i => rawEntry i 1) (rowsOf (r1_39 ++ r1_40)) (384090, 362673) 1408 = true :=
  pieceOK_join_map (start := 45097) (mid := 46431) (stop := 47790)
    (f := rowOf) (rs := r1_39) (ss := r1_40)
    (a := (321229, 38541)) (b := (80535, 343225)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_39 hrows) (p_direct_check_1_40 hrows)

private theorem combine_1_36 (hrows : RowsOK) :
    pieceOK 43709 47790 weights (fun i => rawEntry i 1) (rowsOf (r1_38 ++ (r1_39 ++ r1_40))) (715308, 771257) 2112 = true :=
  pieceOK_join_map (start := 43709) (mid := 45097) (stop := 47790)
    (f := rowOf) (rs := r1_38) (ss := (r1_39 ++ r1_40))
    (a := (996982, 743514)) (b := (384090, 362673)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_38 hrows) (combine_1_35 hrows)

private theorem combine_1_37 (hrows : RowsOK) :
    pieceOK 39811 47790 weights (fun i => rawEntry i 1) (rowsOf ((r1_35 ++ (r1_36 ++ r1_37)) ++ (r1_38 ++ (r1_39 ++ r1_40)))) (846198, 529142) 4224 = true :=
  pieceOK_join_map (start := 39811) (mid := 43709) (stop := 47790)
    (f := rowOf) (rs := (r1_35 ++ (r1_36 ++ r1_37))) (ss := (r1_38 ++ (r1_39 ++ r1_40)))
    (a := (394074, 119879)) (b := (715308, 771257)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_34 hrows) (combine_1_36 hrows)

private theorem combine_1_38 (hrows : RowsOK) :
    pieceOK 49151 51881 weights (fun i => rawEntry i 1) (rowsOf (r1_42 ++ r1_43)) (628124, 616526) 1408 = true :=
  pieceOK_join_map (start := 49151) (mid := 50495) (stop := 51881)
    (f := rowOf) (rs := r1_42) (ss := r1_43)
    (a := (815101, 779156)) (b := (391777, 451003)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_42 hrows) (p_direct_check_1_43 hrows)

private theorem combine_1_39 (hrows : RowsOK) :
    pieceOK 47790 51881 weights (fun i => rawEntry i 1) (rowsOf (r1_41 ++ (r1_42 ++ r1_43))) (824765, 438105) 2112 = true :=
  pieceOK_join_map (start := 47790) (mid := 49151) (stop := 51881)
    (f := rowOf) (rs := r1_41) (ss := (r1_42 ++ r1_43))
    (a := (327713, 968471)) (b := (628124, 616526)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_41 hrows) (combine_1_38 hrows)

private theorem combine_1_40 (hrows : RowsOK) :
    pieceOK 53230 56023 weights (fun i => rawEntry i 1) (rowsOf (r1_45 ++ r1_46)) (844702, 310350) 1408 = true :=
  pieceOK_join_map (start := 53230) (mid := 54659) (stop := 56023)
    (f := rowOf) (rs := r1_45) (ss := r1_46)
    (a := (512631, 205020)) (b := (733673, 298227)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_45 hrows) (p_direct_check_1_46 hrows)

private theorem combine_1_41 (hrows : RowsOK) :
    pieceOK 51881 56023 weights (fun i => rawEntry i 1) (rowsOf (r1_44 ++ (r1_45 ++ r1_46))) (686965, 223295) 2112 = true :=
  pieceOK_join_map (start := 51881) (mid := 53230) (stop := 56023)
    (f := rowOf) (rs := r1_44) (ss := (r1_45 ++ r1_46))
    (a := (432363, 218363)) (b := (844702, 310350)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_44 hrows) (combine_1_40 hrows)

private theorem combine_1_42 (hrows : RowsOK) :
    pieceOK 47790 56023 weights (fun i => rawEntry i 1) (rowsOf ((r1_41 ++ (r1_42 ++ r1_43)) ++ (r1_44 ++ (r1_45 ++ r1_46)))) (454344, 906835) 4224 = true :=
  pieceOK_join_map (start := 47790) (mid := 51881) (stop := 56023)
    (f := rowOf) (rs := (r1_41 ++ (r1_42 ++ r1_43))) (ss := (r1_44 ++ (r1_45 ++ r1_46)))
    (a := (824765, 438105)) (b := (686965, 223295)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_39 hrows) (combine_1_41 hrows)

private theorem combine_1_43 (hrows : RowsOK) :
    pieceOK 39811 56023 weights (fun i => rawEntry i 1) (rowsOf (((r1_35 ++ (r1_36 ++ r1_37)) ++ (r1_38 ++ (r1_39 ++ r1_40))) ++ ((r1_41 ++ (r1_42 ++ r1_43)) ++ (r1_44 ++ (r1_45 ++ r1_46))))) (657342, 77029) 8448 = true :=
  pieceOK_join_map (start := 39811) (mid := 47790) (stop := 56023)
    (f := rowOf) (rs := ((r1_35 ++ (r1_36 ++ r1_37)) ++ (r1_38 ++ (r1_39 ++ r1_40)))) (ss := ((r1_41 ++ (r1_42 ++ r1_43)) ++ (r1_44 ++ (r1_45 ++ r1_46))))
    (a := (846198, 529142)) (b := (454344, 906835)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_1_37 hrows) (combine_1_42 hrows)

private theorem combine_1_44 (hrows : RowsOK) :
    pieceOK 24877 56023 weights (fun i => rawEntry i 1) (rowsOf ((((r1_23 ++ (r1_24 ++ r1_25)) ++ (r1_26 ++ (r1_27 ++ r1_28))) ++ ((r1_29 ++ (r1_30 ++ r1_31)) ++ (r1_32 ++ (r1_33 ++ r1_34)))) ++ (((r1_35 ++ (r1_36 ++ r1_37)) ++ (r1_38 ++ (r1_39 ++ r1_40))) ++ ((r1_41 ++ (r1_42 ++ r1_43)) ++ (r1_44 ++ (r1_45 ++ r1_46)))))) (64941, 921830) 16896 = true :=
  pieceOK_join_map (start := 24877) (mid := 39811) (stop := 56023)
    (f := rowOf) (rs := (((r1_23 ++ (r1_24 ++ r1_25)) ++ (r1_26 ++ (r1_27 ++ r1_28))) ++ ((r1_29 ++ (r1_30 ++ r1_31)) ++ (r1_32 ++ (r1_33 ++ r1_34))))) (ss := (((r1_35 ++ (r1_36 ++ r1_37)) ++ (r1_38 ++ (r1_39 ++ r1_40))) ++ ((r1_41 ++ (r1_42 ++ r1_43)) ++ (r1_44 ++ (r1_45 ++ r1_46)))))
    (a := (719379, 343569)) (b := (657342, 77029)) (k := 8448) (l := 8448)
    (by decide) (by decide) (combine_1_32 hrows) (combine_1_43 hrows)

private theorem combine_1_45 (hrows : RowsOK) :
    pieceOK 0 56023 weights (fun i => rawEntry i 1) (rowsOf (((((r1_0 ++ r1_1) ++ (r1_2 ++ (r1_3 ++ r1_4))) ++ ((r1_5 ++ (r1_6 ++ r1_7)) ++ (r1_8 ++ (r1_9 ++ r1_10)))) ++ (((r1_11 ++ (r1_12 ++ r1_13)) ++ (r1_14 ++ (r1_15 ++ r1_16))) ++ ((r1_17 ++ (r1_18 ++ r1_19)) ++ (r1_20 ++ (r1_21 ++ r1_22))))) ++ ((((r1_23 ++ (r1_24 ++ r1_25)) ++ (r1_26 ++ (r1_27 ++ r1_28))) ++ ((r1_29 ++ (r1_30 ++ r1_31)) ++ (r1_32 ++ (r1_33 ++ r1_34)))) ++ (((r1_35 ++ (r1_36 ++ r1_37)) ++ (r1_38 ++ (r1_39 ++ r1_40))) ++ ((r1_41 ++ (r1_42 ++ r1_43)) ++ (r1_44 ++ (r1_45 ++ r1_46))))))) (98850, 877774) 33088 = true :=
  pieceOK_join_map (start := 0) (mid := 24877) (stop := 56023)
    (f := rowOf) (rs := ((((r1_0 ++ r1_1) ++ (r1_2 ++ (r1_3 ++ r1_4))) ++ ((r1_5 ++ (r1_6 ++ r1_7)) ++ (r1_8 ++ (r1_9 ++ r1_10)))) ++ (((r1_11 ++ (r1_12 ++ r1_13)) ++ (r1_14 ++ (r1_15 ++ r1_16))) ++ ((r1_17 ++ (r1_18 ++ r1_19)) ++ (r1_20 ++ (r1_21 ++ r1_22)))))) (ss := ((((r1_23 ++ (r1_24 ++ r1_25)) ++ (r1_26 ++ (r1_27 ++ r1_28))) ++ ((r1_29 ++ (r1_30 ++ r1_31)) ++ (r1_32 ++ (r1_33 ++ r1_34)))) ++ (((r1_35 ++ (r1_36 ++ r1_37)) ++ (r1_38 ++ (r1_39 ++ r1_40))) ++ ((r1_41 ++ (r1_42 ++ r1_43)) ++ (r1_44 ++ (r1_45 ++ r1_46))))))
    (a := (98191, 199077)) (b := (64941, 921830)) (k := 16192) (l := 16896)
    (by decide) (by decide) (combine_1_21 hrows) (combine_1_44 hrows)

private theorem combine_1_46 (hrows : RowsOK) :
    pieceOK 57473 60350 weights (fun i => rawEntry i 1) (rowsOf (r1_48 ++ r1_49)) (929924, 776217) 1408 = true :=
  pieceOK_join_map (start := 57473) (mid := 58920) (stop := 60350)
    (f := rowOf) (rs := r1_48) (ss := r1_49)
    (a := (501821, 404164)) (b := (628921, 817892)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_48 hrows) (p_direct_check_1_49 hrows)

private theorem combine_1_47 (hrows : RowsOK) :
    pieceOK 56023 60350 weights (fun i => rawEntry i 1) (rowsOf (r1_47 ++ (r1_48 ++ r1_49))) (490407, 1026516) 2112 = true :=
  pieceOK_join_map (start := 56023) (mid := 57473) (stop := 60350)
    (f := rowOf) (rs := r1_47) (ss := (r1_48 ++ r1_49))
    (a := (609059, 815565)) (b := (929924, 776217)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_47 hrows) (combine_1_46 hrows)

private theorem combine_1_48 (hrows : RowsOK) :
    pieceOK 61779 64710 weights (fun i => rawEntry i 1) (rowsOf (r1_51 ++ r1_52)) (750596, 709567) 1408 = true :=
  pieceOK_join_map (start := 61779) (mid := 63248) (stop := 64710)
    (f := rowOf) (rs := r1_51) (ss := r1_52)
    (a := (640206, 716371)) (b := (176330, 48422)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_51 hrows) (p_direct_check_1_52 hrows)

private theorem combine_1_49 (hrows : RowsOK) :
    pieceOK 60350 64710 weights (fun i => rawEntry i 1) (rowsOf (r1_50 ++ (r1_51 ++ r1_52))) (166505, 901166) 2112 = true :=
  pieceOK_join_map (start := 60350) (mid := 61779) (stop := 64710)
    (f := rowOf) (rs := r1_50) (ss := (r1_51 ++ r1_52))
    (a := (654957, 944021)) (b := (750596, 709567)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_50 hrows) (combine_1_48 hrows)

private theorem combine_1_50 (hrows : RowsOK) :
    pieceOK 56023 64710 weights (fun i => rawEntry i 1) (rowsOf ((r1_47 ++ (r1_48 ++ r1_49)) ++ (r1_50 ++ (r1_51 ++ r1_52)))) (389582, 25563) 4224 = true :=
  pieceOK_join_map (start := 56023) (mid := 60350) (stop := 64710)
    (f := rowOf) (rs := (r1_47 ++ (r1_48 ++ r1_49))) (ss := (r1_50 ++ (r1_51 ++ r1_52)))
    (a := (490407, 1026516)) (b := (166505, 901166)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_47 hrows) (combine_1_49 hrows)

private theorem combine_1_51 (hrows : RowsOK) :
    pieceOK 66222 69253 weights (fun i => rawEntry i 1) (rowsOf (r1_54 ++ r1_55)) (885470, 547445) 1408 = true :=
  pieceOK_join_map (start := 66222) (mid := 67690) (stop := 69253)
    (f := rowOf) (rs := r1_54) (ss := r1_55)
    (a := (247272, 148416)) (b := (935734, 547989)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_54 hrows) (p_direct_check_1_55 hrows)

private theorem combine_1_52 (hrows : RowsOK) :
    pieceOK 64710 69253 weights (fun i => rawEntry i 1) (rowsOf (r1_53 ++ (r1_54 ++ r1_55))) (192497, 819316) 2112 = true :=
  pieceOK_join_map (start := 64710) (mid := 66222) (stop := 69253)
    (f := rowOf) (rs := r1_53) (ss := (r1_54 ++ r1_55))
    (a := (1010991, 645647)) (b := (885470, 547445)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_53 hrows) (combine_1_51 hrows)

private theorem combine_1_53 (hrows : RowsOK) :
    pieceOK 70790 73788 weights (fun i => rawEntry i 1) (rowsOf (r1_57 ++ r1_58)) (984887, 651685) 1408 = true :=
  pieceOK_join_map (start := 70790) (mid := 72258) (stop := 73788)
    (f := rowOf) (rs := r1_57) (ss := r1_58)
    (a := (926339, 246711)) (b := (75188, 660114)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_57 hrows) (p_direct_check_1_58 hrows)

private theorem combine_1_54 (hrows : RowsOK) :
    pieceOK 69253 73788 weights (fun i => rawEntry i 1) (rowsOf (r1_56 ++ (r1_57 ++ r1_58))) (1036137, 339904) 2112 = true :=
  pieceOK_join_map (start := 69253) (mid := 70790) (stop := 73788)
    (f := rowOf) (rs := r1_56) (ss := (r1_57 ++ r1_58))
    (a := (51294, 843379)) (b := (984887, 651685)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_56 hrows) (combine_1_53 hrows)

private theorem combine_1_55 (hrows : RowsOK) :
    pieceOK 64710 73788 weights (fun i => rawEntry i 1) (rowsOf ((r1_53 ++ (r1_54 ++ r1_55)) ++ (r1_56 ++ (r1_57 ++ r1_58)))) (860312, 745685) 4224 = true :=
  pieceOK_join_map (start := 64710) (mid := 69253) (stop := 73788)
    (f := rowOf) (rs := (r1_53 ++ (r1_54 ++ r1_55))) (ss := (r1_56 ++ (r1_57 ++ r1_58)))
    (a := (192497, 819316)) (b := (1036137, 339904)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_52 hrows) (combine_1_54 hrows)

private theorem combine_1_56 (hrows : RowsOK) :
    pieceOK 56023 73788 weights (fun i => rawEntry i 1) (rowsOf (((r1_47 ++ (r1_48 ++ r1_49)) ++ (r1_50 ++ (r1_51 ++ r1_52))) ++ ((r1_53 ++ (r1_54 ++ r1_55)) ++ (r1_56 ++ (r1_57 ++ r1_58))))) (577878, 926598) 8448 = true :=
  pieceOK_join_map (start := 56023) (mid := 64710) (stop := 73788)
    (f := rowOf) (rs := ((r1_47 ++ (r1_48 ++ r1_49)) ++ (r1_50 ++ (r1_51 ++ r1_52)))) (ss := ((r1_53 ++ (r1_54 ++ r1_55)) ++ (r1_56 ++ (r1_57 ++ r1_58))))
    (a := (389582, 25563)) (b := (860312, 745685)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_1_50 hrows) (combine_1_55 hrows)

private theorem combine_1_57 (hrows : RowsOK) :
    pieceOK 75352 78355 weights (fun i => rawEntry i 1) (rowsOf (r1_60 ++ r1_61)) (434416, 653155) 1408 = true :=
  pieceOK_join_map (start := 75352) (mid := 76848) (stop := 78355)
    (f := rowOf) (rs := r1_60) (ss := r1_61)
    (a := (19914, 132104)) (b := (453946, 769633)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_60 hrows) (p_direct_check_1_61 hrows)

private theorem combine_1_58 (hrows : RowsOK) :
    pieceOK 73788 78355 weights (fun i => rawEntry i 1) (rowsOf (r1_59 ++ (r1_60 ++ r1_61))) (179157, 773835) 2112 = true :=
  pieceOK_join_map (start := 73788) (mid := 75352) (stop := 78355)
    (f := rowOf) (rs := r1_59) (ss := (r1_60 ++ r1_61))
    (a := (269093, 407944)) (b := (434416, 653155)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_59 hrows) (combine_1_57 hrows)

private theorem combine_1_59 (hrows : RowsOK) :
    pieceOK 79931 83067 weights (fun i => rawEntry i 1) (rowsOf (r1_63 ++ r1_64)) (514842, 474728) 1408 = true :=
  pieceOK_join_map (start := 79931) (mid := 81429) (stop := 83067)
    (f := rowOf) (rs := r1_63) (ss := r1_64)
    (a := (206318, 395604)) (b := (327412, 70616)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_63 hrows) (p_direct_check_1_64 hrows)

private theorem combine_1_60 (hrows : RowsOK) :
    pieceOK 78355 83067 weights (fun i => rawEntry i 1) (rowsOf (r1_62 ++ (r1_63 ++ r1_64))) (927872, 608383) 2112 = true :=
  pieceOK_join_map (start := 78355) (mid := 79931) (stop := 83067)
    (f := rowOf) (rs := r1_62) (ss := (r1_63 ++ r1_64))
    (a := (652186, 1025293)) (b := (514842, 474728)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_62 hrows) (combine_1_59 hrows)

private theorem combine_1_61 (hrows : RowsOK) :
    pieceOK 73788 83067 weights (fun i => rawEntry i 1) (rowsOf ((r1_59 ++ (r1_60 ++ r1_61)) ++ (r1_62 ++ (r1_63 ++ r1_64)))) (824149, 44596) 4224 = true :=
  pieceOK_join_map (start := 73788) (mid := 78355) (stop := 83067)
    (f := rowOf) (rs := (r1_59 ++ (r1_60 ++ r1_61))) (ss := (r1_62 ++ (r1_63 ++ r1_64)))
    (a := (179157, 773835)) (b := (927872, 608383)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_58 hrows) (combine_1_60 hrows)

private theorem combine_1_62 (hrows : RowsOK) :
    pieceOK 84622 87845 weights (fun i => rawEntry i 1) (rowsOf (r1_66 ++ r1_67)) (459368, 623991) 1408 = true :=
  pieceOK_join_map (start := 84622) (mid := 86249) (stop := 87845)
    (f := rowOf) (rs := r1_66) (ss := r1_67)
    (a := (626758, 743417)) (b := (954926, 672392)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_66 hrows) (p_direct_check_1_67 hrows)

private theorem combine_1_63 (hrows : RowsOK) :
    pieceOK 83067 87845 weights (fun i => rawEntry i 1) (rowsOf (r1_65 ++ (r1_66 ++ r1_67))) (138849, 250697) 2112 = true :=
  pieceOK_join_map (start := 83067) (mid := 84622) (stop := 87845)
    (f := rowOf) (rs := r1_65) (ss := (r1_66 ++ r1_67))
    (a := (334857, 1005110)) (b := (459368, 623991)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_65 hrows) (combine_1_62 hrows)

private theorem combine_1_64 (hrows : RowsOK) :
    pieceOK 89386 92650 weights (fun i => rawEntry i 1) (rowsOf (r1_69 ++ r1_70)) (249328, 631332) 1408 = true :=
  pieceOK_join_map (start := 89386) (mid := 90999) (stop := 92650)
    (f := rowOf) (rs := r1_69) (ss := r1_70)
    (a := (553943, 734880)) (b := (769575, 697987)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_69 hrows) (p_direct_check_1_70 hrows)

private theorem combine_1_65 (hrows : RowsOK) :
    pieceOK 87845 92650 weights (fun i => rawEntry i 1) (rowsOf (r1_68 ++ (r1_69 ++ r1_70))) (869606, 391252) 2112 = true :=
  pieceOK_join_map (start := 87845) (mid := 89386) (stop := 92650)
    (f := rowOf) (rs := r1_68) (ss := (r1_69 ++ r1_70))
    (a := (952598, 971616)) (b := (249328, 631332)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_68 hrows) (combine_1_64 hrows)

private theorem combine_1_66 (hrows : RowsOK) :
    pieceOK 83067 92650 weights (fun i => rawEntry i 1) (rowsOf ((r1_65 ++ (r1_66 ++ r1_67)) ++ (r1_68 ++ (r1_69 ++ r1_70)))) (1006215, 405373) 4224 = true :=
  pieceOK_join_map (start := 83067) (mid := 87845) (stop := 92650)
    (f := rowOf) (rs := (r1_65 ++ (r1_66 ++ r1_67))) (ss := (r1_68 ++ (r1_69 ++ r1_70)))
    (a := (138849, 250697)) (b := (869606, 391252)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_63 hrows) (combine_1_65 hrows)

private theorem combine_1_67 (hrows : RowsOK) :
    pieceOK 73788 92650 weights (fun i => rawEntry i 1) (rowsOf (((r1_59 ++ (r1_60 ++ r1_61)) ++ (r1_62 ++ (r1_63 ++ r1_64))) ++ ((r1_65 ++ (r1_66 ++ r1_67)) ++ (r1_68 ++ (r1_69 ++ r1_70))))) (248274, 693068) 8448 = true :=
  pieceOK_join_map (start := 73788) (mid := 83067) (stop := 92650)
    (f := rowOf) (rs := ((r1_59 ++ (r1_60 ++ r1_61)) ++ (r1_62 ++ (r1_63 ++ r1_64)))) (ss := ((r1_65 ++ (r1_66 ++ r1_67)) ++ (r1_68 ++ (r1_69 ++ r1_70))))
    (a := (824149, 44596)) (b := (1006215, 405373)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_1_61 hrows) (combine_1_66 hrows)

private theorem combine_1_68 (hrows : RowsOK) :
    pieceOK 56023 92650 weights (fun i => rawEntry i 1) (rowsOf ((((r1_47 ++ (r1_48 ++ r1_49)) ++ (r1_50 ++ (r1_51 ++ r1_52))) ++ ((r1_53 ++ (r1_54 ++ r1_55)) ++ (r1_56 ++ (r1_57 ++ r1_58)))) ++ (((r1_59 ++ (r1_60 ++ r1_61)) ++ (r1_62 ++ (r1_63 ++ r1_64))) ++ ((r1_65 ++ (r1_66 ++ r1_67)) ++ (r1_68 ++ (r1_69 ++ r1_70)))))) (727172, 291224) 16896 = true :=
  pieceOK_join_map (start := 56023) (mid := 73788) (stop := 92650)
    (f := rowOf) (rs := (((r1_47 ++ (r1_48 ++ r1_49)) ++ (r1_50 ++ (r1_51 ++ r1_52))) ++ ((r1_53 ++ (r1_54 ++ r1_55)) ++ (r1_56 ++ (r1_57 ++ r1_58))))) (ss := (((r1_59 ++ (r1_60 ++ r1_61)) ++ (r1_62 ++ (r1_63 ++ r1_64))) ++ ((r1_65 ++ (r1_66 ++ r1_67)) ++ (r1_68 ++ (r1_69 ++ r1_70)))))
    (a := (577878, 926598)) (b := (248274, 693068)) (k := 8448) (l := 8448)
    (by decide) (by decide) (combine_1_56 hrows) (combine_1_67 hrows)

private theorem combine_1_69 (hrows : RowsOK) :
    pieceOK 94240 97610 weights (fun i => rawEntry i 1) (rowsOf (r1_72 ++ r1_73)) (498229, 408145) 1408 = true :=
  pieceOK_join_map (start := 94240) (mid := 95893) (stop := 97610)
    (f := rowOf) (rs := r1_72) (ss := r1_73)
    (a := (893571, 661229)) (b := (669878, 265278)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_72 hrows) (p_direct_check_1_73 hrows)

private theorem combine_1_70 (hrows : RowsOK) :
    pieceOK 92650 97610 weights (fun i => rawEntry i 1) (rowsOf (r1_71 ++ (r1_72 ++ r1_73))) (849475, 831409) 2112 = true :=
  pieceOK_join_map (start := 92650) (mid := 94240) (stop := 97610)
    (f := rowOf) (rs := r1_71) (ss := (r1_72 ++ r1_73))
    (a := (748662, 630228)) (b := (498229, 408145)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_71 hrows) (combine_1_69 hrows)

private theorem combine_1_71 (hrows : RowsOK) :
    pieceOK 99273 102682 weights (fun i => rawEntry i 1) (rowsOf (r1_75 ++ r1_76)) (326942, 63255) 1408 = true :=
  pieceOK_join_map (start := 99273) (mid := 101002) (stop := 102682)
    (f := rowOf) (rs := r1_75) (ss := r1_76)
    (a := (396523, 586144)) (b := (193013, 656982)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_75 hrows) (p_direct_check_1_76 hrows)

private theorem combine_1_72 (hrows : RowsOK) :
    pieceOK 97610 102682 weights (fun i => rawEntry i 1) (rowsOf (r1_74 ++ (r1_75 ++ r1_76))) (607525, 576222) 2112 = true :=
  pieceOK_join_map (start := 97610) (mid := 99273) (stop := 102682)
    (f := rowOf) (rs := r1_74) (ss := (r1_75 ++ r1_76))
    (a := (899131, 820691)) (b := (326942, 63255)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_74 hrows) (combine_1_71 hrows)

private theorem combine_1_73 (hrows : RowsOK) :
    pieceOK 92650 102682 weights (fun i => rawEntry i 1) (rowsOf ((r1_71 ++ (r1_72 ++ r1_73)) ++ (r1_74 ++ (r1_75 ++ r1_76)))) (373606, 794990) 4224 = true :=
  pieceOK_join_map (start := 92650) (mid := 97610) (stop := 102682)
    (f := rowOf) (rs := (r1_71 ++ (r1_72 ++ r1_73))) (ss := (r1_74 ++ (r1_75 ++ r1_76)))
    (a := (849475, 831409)) (b := (607525, 576222)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_70 hrows) (combine_1_72 hrows)

private theorem combine_1_74 (hrows : RowsOK) :
    pieceOK 104395 107889 weights (fun i => rawEntry i 1) (rowsOf (r1_78 ++ r1_79)) (848008, 737234) 1408 = true :=
  pieceOK_join_map (start := 104395) (mid := 106127) (stop := 107889)
    (f := rowOf) (rs := r1_78) (ss := r1_79)
    (a := (982770, 933014)) (b := (134778, 462134)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_78 hrows) (p_direct_check_1_79 hrows)

private theorem combine_1_75 (hrows : RowsOK) :
    pieceOK 102682 107889 weights (fun i => rawEntry i 1) (rowsOf (r1_77 ++ (r1_78 ++ r1_79))) (238479, 11769) 2112 = true :=
  pieceOK_join_map (start := 102682) (mid := 104395) (stop := 107889)
    (f := rowOf) (rs := r1_77) (ss := (r1_78 ++ r1_79))
    (a := (1004295, 475691)) (b := (848008, 737234)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_77 hrows) (combine_1_74 hrows)

private theorem combine_1_76 (hrows : RowsOK) :
    pieceOK 109673 113108 weights (fun i => rawEntry i 1) (rowsOf (r1_81 ++ r1_82)) (593168, 461596) 1408 = true :=
  pieceOK_join_map (start := 109673) (mid := 111339) (stop := 113108)
    (f := rowOf) (rs := r1_81) (ss := r1_82)
    (a := (256988, 685656)) (b := (714444, 1023880)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_81 hrows) (p_direct_check_1_82 hrows)

private theorem combine_1_77 (hrows : RowsOK) :
    pieceOK 107889 113108 weights (fun i => rawEntry i 1) (rowsOf (r1_80 ++ (r1_81 ++ r1_82))) (507091, 192695) 2112 = true :=
  pieceOK_join_map (start := 107889) (mid := 109673) (stop := 113108)
    (f := rowOf) (rs := r1_80) (ss := (r1_81 ++ r1_82))
    (a := (963011, 916139)) (b := (593168, 461596)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_80 hrows) (combine_1_76 hrows)

private theorem combine_1_78 (hrows : RowsOK) :
    pieceOK 102682 113108 weights (fun i => rawEntry i 1) (rowsOf ((r1_77 ++ (r1_78 ++ r1_79)) ++ (r1_80 ++ (r1_81 ++ r1_82)))) (270172, 97741) 4224 = true :=
  pieceOK_join_map (start := 102682) (mid := 107889) (stop := 113108)
    (f := rowOf) (rs := (r1_77 ++ (r1_78 ++ r1_79))) (ss := (r1_80 ++ (r1_81 ++ r1_82)))
    (a := (238479, 11769)) (b := (507091, 192695)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_75 hrows) (combine_1_77 hrows)

private theorem combine_1_79 (hrows : RowsOK) :
    pieceOK 92650 113108 weights (fun i => rawEntry i 1) (rowsOf (((r1_71 ++ (r1_72 ++ r1_73)) ++ (r1_74 ++ (r1_75 ++ r1_76))) ++ ((r1_77 ++ (r1_78 ++ r1_79)) ++ (r1_80 ++ (r1_81 ++ r1_82))))) (109626, 610279) 8448 = true :=
  pieceOK_join_map (start := 92650) (mid := 102682) (stop := 113108)
    (f := rowOf) (rs := ((r1_71 ++ (r1_72 ++ r1_73)) ++ (r1_74 ++ (r1_75 ++ r1_76)))) (ss := ((r1_77 ++ (r1_78 ++ r1_79)) ++ (r1_80 ++ (r1_81 ++ r1_82))))
    (a := (373606, 794990)) (b := (270172, 97741)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_1_73 hrows) (combine_1_78 hrows)

private theorem combine_1_80 (hrows : RowsOK) :
    pieceOK 114818 118445 weights (fun i => rawEntry i 1) (rowsOf (r1_84 ++ r1_85)) (908229, 829516) 1408 = true :=
  pieceOK_join_map (start := 114818) (mid := 116590) (stop := 118445)
    (f := rowOf) (rs := r1_84) (ss := r1_85)
    (a := (73900, 1003502)) (b := (850793, 247690)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_84 hrows) (p_direct_check_1_85 hrows)

private theorem combine_1_81 (hrows : RowsOK) :
    pieceOK 113108 118445 weights (fun i => rawEntry i 1) (rowsOf (r1_83 ++ (r1_84 ++ r1_85))) (788692, 384511) 2112 = true :=
  pieceOK_join_map (start := 113108) (mid := 114818) (stop := 118445)
    (f := rowOf) (rs := r1_83) (ss := (r1_84 ++ r1_85))
    (a := (119569, 566962)) (b := (908229, 829516)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_83 hrows) (combine_1_80 hrows)

private theorem combine_1_82 (hrows : RowsOK) :
    pieceOK 120219 123803 weights (fun i => rawEntry i 1) (rowsOf (r1_87 ++ r1_88)) (323767, 739382) 1408 = true :=
  pieceOK_join_map (start := 120219) (mid := 121998) (stop := 123803)
    (f := rowOf) (rs := r1_87) (ss := r1_88)
    (a := (27095, 907588)) (b := (301408, 432178)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_87 hrows) (p_direct_check_1_88 hrows)

private theorem combine_1_83 (hrows : RowsOK) :
    pieceOK 118445 123803 weights (fun i => rawEntry i 1) (rowsOf (r1_86 ++ (r1_87 ++ r1_88))) (253455, 145317) 2112 = true :=
  pieceOK_join_map (start := 118445) (mid := 120219) (stop := 123803)
    (f := rowOf) (rs := r1_86) (ss := (r1_87 ++ r1_88))
    (a := (470712, 876323)) (b := (323767, 739382)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_86 hrows) (combine_1_82 hrows)

private theorem combine_1_84 (hrows : RowsOK) :
    pieceOK 113108 123803 weights (fun i => rawEntry i 1) (rowsOf ((r1_83 ++ (r1_84 ++ r1_85)) ++ (r1_86 ++ (r1_87 ++ r1_88)))) (1038043, 516702) 4224 = true :=
  pieceOK_join_map (start := 113108) (mid := 118445) (stop := 123803)
    (f := rowOf) (rs := (r1_83 ++ (r1_84 ++ r1_85))) (ss := (r1_86 ++ (r1_87 ++ r1_88)))
    (a := (788692, 384511)) (b := (253455, 145317)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_1_81 hrows) (combine_1_83 hrows)

private theorem combine_1_85 (hrows : RowsOK) :
    pieceOK 125718 129368 weights (fun i => rawEntry i 1) (rowsOf (r1_90 ++ r1_91)) (207681, 385941) 1408 = true :=
  pieceOK_join_map (start := 125718) (mid := 127556) (stop := 129368)
    (f := rowOf) (rs := r1_90) (ss := r1_91)
    (a := (833792, 155806)) (b := (1020481, 725771)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_1_90 hrows) (p_direct_check_1_91 hrows)

private theorem combine_1_86 (hrows : RowsOK) :
    pieceOK 123803 129368 weights (fun i => rawEntry i 1) (rowsOf (r1_89 ++ (r1_90 ++ r1_91))) (495079, 853594) 2112 = true :=
  pieceOK_join_map (start := 123803) (mid := 125718) (stop := 129368)
    (f := rowOf) (rs := r1_89) (ss := (r1_90 ++ r1_91))
    (a := (304806, 575439)) (b := (207681, 385941)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_1_89 hrows) (combine_1_85 hrows)

private theorem combine_1_87 (hrows : RowsOK) :
    pieceOK 131307 149155 weights (fun i => rawEntry i 1) (rowsOf (r1_93 ++ r1_94)) (791429, 253693) 897 = true :=
  pieceOK_join_map (start := 131307) (mid := 133171) (stop := 149155)
    (f := rowOf) (rs := r1_93) (ss := r1_94)
    (a := (443714, 936003)) (b := (710343, 1004284)) (k := 704) (l := 193)
    (by decide) (by decide) (p_direct_check_1_93 hrows) (p_direct_check_1_94 hrows)

private theorem combine_1_88 (hrows : RowsOK) :
    pieceOK 129368 149155 weights (fun i => rawEntry i 1) (rowsOf (r1_92 ++ (r1_93 ++ r1_94))) (224672, 511464) 1601 = true :=
  pieceOK_join_map (start := 129368) (mid := 131307) (stop := 149155)
    (f := rowOf) (rs := r1_92) (ss := (r1_93 ++ r1_94))
    (a := (1015333, 524560)) (b := (791429, 253693)) (k := 704) (l := 897)
    (by decide) (by decide) (p_direct_check_1_92 hrows) (combine_1_87 hrows)

private theorem combine_1_89 (hrows : RowsOK) :
    pieceOK 123803 149155 weights (fun i => rawEntry i 1) (rowsOf ((r1_89 ++ (r1_90 ++ r1_91)) ++ (r1_92 ++ (r1_93 ++ r1_94)))) (319559, 640530) 3713 = true :=
  pieceOK_join_map (start := 123803) (mid := 129368) (stop := 149155)
    (f := rowOf) (rs := (r1_89 ++ (r1_90 ++ r1_91))) (ss := (r1_92 ++ (r1_93 ++ r1_94)))
    (a := (495079, 853594)) (b := (224672, 511464)) (k := 2112) (l := 1601)
    (by decide) (by decide) (combine_1_86 hrows) (combine_1_88 hrows)

private theorem combine_1_90 (hrows : RowsOK) :
    pieceOK 113108 149155 weights (fun i => rawEntry i 1) (rowsOf (((r1_83 ++ (r1_84 ++ r1_85)) ++ (r1_86 ++ (r1_87 ++ r1_88))) ++ ((r1_89 ++ (r1_90 ++ r1_91)) ++ (r1_92 ++ (r1_93 ++ r1_94))))) (734876, 713743) 7937 = true :=
  pieceOK_join_map (start := 113108) (mid := 123803) (stop := 149155)
    (f := rowOf) (rs := ((r1_83 ++ (r1_84 ++ r1_85)) ++ (r1_86 ++ (r1_87 ++ r1_88)))) (ss := ((r1_89 ++ (r1_90 ++ r1_91)) ++ (r1_92 ++ (r1_93 ++ r1_94))))
    (a := (1038043, 516702)) (b := (319559, 640530)) (k := 4224) (l := 3713)
    (by decide) (by decide) (combine_1_84 hrows) (combine_1_89 hrows)

private theorem combine_1_91 (hrows : RowsOK) :
    pieceOK 92650 149155 weights (fun i => rawEntry i 1) (rowsOf ((((r1_71 ++ (r1_72 ++ r1_73)) ++ (r1_74 ++ (r1_75 ++ r1_76))) ++ ((r1_77 ++ (r1_78 ++ r1_79)) ++ (r1_80 ++ (r1_81 ++ r1_82)))) ++ (((r1_83 ++ (r1_84 ++ r1_85)) ++ (r1_86 ++ (r1_87 ++ r1_88))) ++ ((r1_89 ++ (r1_90 ++ r1_91)) ++ (r1_92 ++ (r1_93 ++ r1_94)))))) (694950, 167920) 16385 = true :=
  pieceOK_join_map (start := 92650) (mid := 113108) (stop := 149155)
    (f := rowOf) (rs := (((r1_71 ++ (r1_72 ++ r1_73)) ++ (r1_74 ++ (r1_75 ++ r1_76))) ++ ((r1_77 ++ (r1_78 ++ r1_79)) ++ (r1_80 ++ (r1_81 ++ r1_82))))) (ss := (((r1_83 ++ (r1_84 ++ r1_85)) ++ (r1_86 ++ (r1_87 ++ r1_88))) ++ ((r1_89 ++ (r1_90 ++ r1_91)) ++ (r1_92 ++ (r1_93 ++ r1_94)))))
    (a := (109626, 610279)) (b := (734876, 713743)) (k := 8448) (l := 7937)
    (by decide) (by decide) (combine_1_79 hrows) (combine_1_90 hrows)

private theorem combine_1_92 (hrows : RowsOK) :
    pieceOK 56023 149155 weights (fun i => rawEntry i 1) (rowsOf (((((r1_47 ++ (r1_48 ++ r1_49)) ++ (r1_50 ++ (r1_51 ++ r1_52))) ++ ((r1_53 ++ (r1_54 ++ r1_55)) ++ (r1_56 ++ (r1_57 ++ r1_58)))) ++ (((r1_59 ++ (r1_60 ++ r1_61)) ++ (r1_62 ++ (r1_63 ++ r1_64))) ++ ((r1_65 ++ (r1_66 ++ r1_67)) ++ (r1_68 ++ (r1_69 ++ r1_70))))) ++ ((((r1_71 ++ (r1_72 ++ r1_73)) ++ (r1_74 ++ (r1_75 ++ r1_76))) ++ ((r1_77 ++ (r1_78 ++ r1_79)) ++ (r1_80 ++ (r1_81 ++ r1_82)))) ++ (((r1_83 ++ (r1_84 ++ r1_85)) ++ (r1_86 ++ (r1_87 ++ r1_88))) ++ ((r1_89 ++ (r1_90 ++ r1_91)) ++ (r1_92 ++ (r1_93 ++ r1_94))))))) (98850, 845548) 33281 = true :=
  pieceOK_join_map (start := 56023) (mid := 92650) (stop := 149155)
    (f := rowOf) (rs := ((((r1_47 ++ (r1_48 ++ r1_49)) ++ (r1_50 ++ (r1_51 ++ r1_52))) ++ ((r1_53 ++ (r1_54 ++ r1_55)) ++ (r1_56 ++ (r1_57 ++ r1_58)))) ++ (((r1_59 ++ (r1_60 ++ r1_61)) ++ (r1_62 ++ (r1_63 ++ r1_64))) ++ ((r1_65 ++ (r1_66 ++ r1_67)) ++ (r1_68 ++ (r1_69 ++ r1_70)))))) (ss := ((((r1_71 ++ (r1_72 ++ r1_73)) ++ (r1_74 ++ (r1_75 ++ r1_76))) ++ ((r1_77 ++ (r1_78 ++ r1_79)) ++ (r1_80 ++ (r1_81 ++ r1_82)))) ++ (((r1_83 ++ (r1_84 ++ r1_85)) ++ (r1_86 ++ (r1_87 ++ r1_88))) ++ ((r1_89 ++ (r1_90 ++ r1_91)) ++ (r1_92 ++ (r1_93 ++ r1_94))))))
    (a := (727172, 291224)) (b := (694950, 167920)) (k := 16896) (l := 16385)
    (by decide) (by decide) (combine_1_68 hrows) (combine_1_91 hrows)

private theorem combine_1_93 (hrows : RowsOK) :
    pieceOK 0 149155 weights (fun i => rawEntry i 1) (rowsOf ((((((r1_0 ++ r1_1) ++ (r1_2 ++ (r1_3 ++ r1_4))) ++ ((r1_5 ++ (r1_6 ++ r1_7)) ++ (r1_8 ++ (r1_9 ++ r1_10)))) ++ (((r1_11 ++ (r1_12 ++ r1_13)) ++ (r1_14 ++ (r1_15 ++ r1_16))) ++ ((r1_17 ++ (r1_18 ++ r1_19)) ++ (r1_20 ++ (r1_21 ++ r1_22))))) ++ ((((r1_23 ++ (r1_24 ++ r1_25)) ++ (r1_26 ++ (r1_27 ++ r1_28))) ++ ((r1_29 ++ (r1_30 ++ r1_31)) ++ (r1_32 ++ (r1_33 ++ r1_34)))) ++ (((r1_35 ++ (r1_36 ++ r1_37)) ++ (r1_38 ++ (r1_39 ++ r1_40))) ++ ((r1_41 ++ (r1_42 ++ r1_43)) ++ (r1_44 ++ (r1_45 ++ r1_46)))))) ++ (((((r1_47 ++ (r1_48 ++ r1_49)) ++ (r1_50 ++ (r1_51 ++ r1_52))) ++ ((r1_53 ++ (r1_54 ++ r1_55)) ++ (r1_56 ++ (r1_57 ++ r1_58)))) ++ (((r1_59 ++ (r1_60 ++ r1_61)) ++ (r1_62 ++ (r1_63 ++ r1_64))) ++ ((r1_65 ++ (r1_66 ++ r1_67)) ++ (r1_68 ++ (r1_69 ++ r1_70))))) ++ ((((r1_71 ++ (r1_72 ++ r1_73)) ++ (r1_74 ++ (r1_75 ++ r1_76))) ++ ((r1_77 ++ (r1_78 ++ r1_79)) ++ (r1_80 ++ (r1_81 ++ r1_82)))) ++ (((r1_83 ++ (r1_84 ++ r1_85)) ++ (r1_86 ++ (r1_87 ++ r1_88))) ++ ((r1_89 ++ (r1_90 ++ r1_91)) ++ (r1_92 ++ (r1_93 ++ r1_94)))))))) (0, 0) 66369 = true :=
  pieceOK_join_map (start := 0) (mid := 56023) (stop := 149155)
    (f := rowOf) (rs := (((((r1_0 ++ r1_1) ++ (r1_2 ++ (r1_3 ++ r1_4))) ++ ((r1_5 ++ (r1_6 ++ r1_7)) ++ (r1_8 ++ (r1_9 ++ r1_10)))) ++ (((r1_11 ++ (r1_12 ++ r1_13)) ++ (r1_14 ++ (r1_15 ++ r1_16))) ++ ((r1_17 ++ (r1_18 ++ r1_19)) ++ (r1_20 ++ (r1_21 ++ r1_22))))) ++ ((((r1_23 ++ (r1_24 ++ r1_25)) ++ (r1_26 ++ (r1_27 ++ r1_28))) ++ ((r1_29 ++ (r1_30 ++ r1_31)) ++ (r1_32 ++ (r1_33 ++ r1_34)))) ++ (((r1_35 ++ (r1_36 ++ r1_37)) ++ (r1_38 ++ (r1_39 ++ r1_40))) ++ ((r1_41 ++ (r1_42 ++ r1_43)) ++ (r1_44 ++ (r1_45 ++ r1_46))))))) (ss := (((((r1_47 ++ (r1_48 ++ r1_49)) ++ (r1_50 ++ (r1_51 ++ r1_52))) ++ ((r1_53 ++ (r1_54 ++ r1_55)) ++ (r1_56 ++ (r1_57 ++ r1_58)))) ++ (((r1_59 ++ (r1_60 ++ r1_61)) ++ (r1_62 ++ (r1_63 ++ r1_64))) ++ ((r1_65 ++ (r1_66 ++ r1_67)) ++ (r1_68 ++ (r1_69 ++ r1_70))))) ++ ((((r1_71 ++ (r1_72 ++ r1_73)) ++ (r1_74 ++ (r1_75 ++ r1_76))) ++ ((r1_77 ++ (r1_78 ++ r1_79)) ++ (r1_80 ++ (r1_81 ++ r1_82)))) ++ (((r1_83 ++ (r1_84 ++ r1_85)) ++ (r1_86 ++ (r1_87 ++ r1_88))) ++ ((r1_89 ++ (r1_90 ++ r1_91)) ++ (r1_92 ++ (r1_93 ++ r1_94)))))))
    (a := (98850, 877774)) (b := (98850, 845548)) (k := 33088) (l := 33281)
    (by decide) (by decide) (combine_1_45 hrows) (combine_1_92 hrows)

private theorem C1all_direct (hrows : RowsOK) :
    pieceOK 0 149155 weights (fun i => rawEntry i 1) (column 1) (0, 0) 66369 = true := by
  change pieceOK 0 149155 weights (fun i => rawEntry i 1) (rowsOf heavy1) (0, 0) 66369 = true
  exact combine_1_93 hrows

theorem C1_direct (hrows : RowsOK) : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1 1 66369 := by
  have h := pieceOK_sound (C1all_direct hrows)
  constructor
  · simp only [FlatLead.scan, Bool.and_true, columnOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, h.2.1.trans (by decide +kernel : (0, 0) = wanted 1)⟩
  · simpa only [sumRange, Nat.add_zero] using h.2.2

theorem allCol001 (hrows : RowsOK) : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1 1 66369 := (C1_direct hrows)

assert_axioms_only allCol001

end Elkies28.K28FourData
