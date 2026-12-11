import K28FourData.Columns
import K28FourData.Heavy10_00
import K28FourData.Heavy10_01
import K28FourData.Heavy10_02
import K28FourData.Heavy10_03
import K28FourData.Heavy10_04
import K28FourData.Heavy10_05
import K28FourData.Heavy10_06
import K28FourData.Heavy10_07
import K28FourData.Heavy10_08
import K28FourData.Heavy10_09
import K28FourData.Heavy10_10
import K28FourData.Heavy10_11
import K28Audit.AxiomCheck

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem p_direct_check_10_0 (hrows : RowsOK) :
    pieceOK 0 971 weights (fun i => rawEntry i 10) (rowsOf r10_0) (0, 937032) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_0

private theorem p_direct_check_10_1 (hrows : RowsOK) :
    pieceOK 971 1936 weights (fun i => rawEntry i 10) (rowsOf r10_1) (0, 818662) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_1

private theorem p_direct_check_10_2 (hrows : RowsOK) :
    pieceOK 1936 2925 weights (fun i => rawEntry i 10) (rowsOf r10_2) (0, 166002) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_2

private theorem p_direct_check_10_3 (hrows : RowsOK) :
    pieceOK 2925 3907 weights (fun i => rawEntry i 10) (rowsOf r10_3) (0, 605662) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_3

private theorem p_direct_check_10_4 (hrows : RowsOK) :
    pieceOK 3907 4929 weights (fun i => rawEntry i 10) (rowsOf r10_4) (0, 647881) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_4

private theorem p_direct_check_10_5 (hrows : RowsOK) :
    pieceOK 4929 5952 weights (fun i => rawEntry i 10) (rowsOf r10_5) (0, 285665) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_5

private theorem p_direct_check_10_6 (hrows : RowsOK) :
    pieceOK 5952 7004 weights (fun i => rawEntry i 10) (rowsOf r10_6) (0, 666361) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_6

private theorem p_direct_check_10_7 (hrows : RowsOK) :
    pieceOK 7004 8017 weights (fun i => rawEntry i 10) (rowsOf r10_7) (0, 778784) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_7

private theorem p_direct_check_10_8 (hrows : RowsOK) :
    pieceOK 8017 9090 weights (fun i => rawEntry i 10) (rowsOf r10_8) (0, 759166) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_8

private theorem p_direct_check_10_9 (hrows : RowsOK) :
    pieceOK 9090 10176 weights (fun i => rawEntry i 10) (rowsOf r10_9) (0, 785329) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_9

private theorem p_direct_check_10_10 (hrows : RowsOK) :
    pieceOK 10176 11261 weights (fun i => rawEntry i 10) (rowsOf r10_10) (0, 804802) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_10

private theorem p_direct_check_10_11 (hrows : RowsOK) :
    pieceOK 11261 12334 weights (fun i => rawEntry i 10) (rowsOf r10_11) (0, 315441) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_11

private theorem p_direct_check_10_12 (hrows : RowsOK) :
    pieceOK 12334 13399 weights (fun i => rawEntry i 10) (rowsOf r10_12) (0, 727758) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_12

private theorem p_direct_check_10_13 (hrows : RowsOK) :
    pieceOK 13399 14464 weights (fun i => rawEntry i 10) (rowsOf r10_13) (0, 473838) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_13

private theorem p_direct_check_10_14 (hrows : RowsOK) :
    pieceOK 14464 15574 weights (fun i => rawEntry i 10) (rowsOf r10_14) (0, 470715) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_14

private theorem p_direct_check_10_15 (hrows : RowsOK) :
    pieceOK 15574 16698 weights (fun i => rawEntry i 10) (rowsOf r10_15) (0, 596743) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_15

private theorem p_direct_check_10_16 (hrows : RowsOK) :
    pieceOK 16698 17843 weights (fun i => rawEntry i 10) (rowsOf r10_16) (0, 247543) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_16

private theorem p_direct_check_10_17 (hrows : RowsOK) :
    pieceOK 17843 18990 weights (fun i => rawEntry i 10) (rowsOf r10_17) (0, 689299) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_17

private theorem p_direct_check_10_18 (hrows : RowsOK) :
    pieceOK 18990 20166 weights (fun i => rawEntry i 10) (rowsOf r10_18) (0, 427224) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_18

private theorem p_direct_check_10_19 (hrows : RowsOK) :
    pieceOK 20166 21312 weights (fun i => rawEntry i 10) (rowsOf r10_19) (0, 818356) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_19

private theorem p_direct_check_10_20 (hrows : RowsOK) :
    pieceOK 21312 22508 weights (fun i => rawEntry i 10) (rowsOf r10_20) (0, 670550) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_20

private theorem p_direct_check_10_21 (hrows : RowsOK) :
    pieceOK 22508 23689 weights (fun i => rawEntry i 10) (rowsOf r10_21) (0, 927692) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_21

private theorem p_direct_check_10_22 (hrows : RowsOK) :
    pieceOK 23689 24877 weights (fun i => rawEntry i 10) (rowsOf r10_22) (0, 479595) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_22

private theorem p_direct_check_10_23 (hrows : RowsOK) :
    pieceOK 24877 26039 weights (fun i => rawEntry i 10) (rowsOf r10_23) (0, 750140) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_23

private theorem p_direct_check_10_24 (hrows : RowsOK) :
    pieceOK 26039 27228 weights (fun i => rawEntry i 10) (rowsOf r10_24) (0, 1025291) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_24

private theorem p_direct_check_10_25 (hrows : RowsOK) :
    pieceOK 27228 28458 weights (fun i => rawEntry i 10) (rowsOf r10_25) (0, 16376) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_25

private theorem p_direct_check_10_26 (hrows : RowsOK) :
    pieceOK 28458 29637 weights (fun i => rawEntry i 10) (rowsOf r10_26) (0, 633705) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_26

private theorem p_direct_check_10_27 (hrows : RowsOK) :
    pieceOK 29637 30894 weights (fun i => rawEntry i 10) (rowsOf r10_27) (0, 40969) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_27

private theorem p_direct_check_10_28 (hrows : RowsOK) :
    pieceOK 30894 32174 weights (fun i => rawEntry i 10) (rowsOf r10_28) (0, 106761) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_28

private theorem p_direct_check_10_29 (hrows : RowsOK) :
    pieceOK 32174 33471 weights (fun i => rawEntry i 10) (rowsOf r10_29) (0, 637320) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_29

private theorem p_direct_check_10_30 (hrows : RowsOK) :
    pieceOK 33471 34707 weights (fun i => rawEntry i 10) (rowsOf r10_30) (0, 146430) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_30

private theorem p_direct_check_10_31 (hrows : RowsOK) :
    pieceOK 34707 35993 weights (fun i => rawEntry i 10) (rowsOf r10_31) (0, 38583) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_31

private theorem p_direct_check_10_32 (hrows : RowsOK) :
    pieceOK 35993 37243 weights (fun i => rawEntry i 10) (rowsOf r10_32) (0, 941418) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_32

private theorem p_direct_check_10_33 (hrows : RowsOK) :
    pieceOK 37243 38511 weights (fun i => rawEntry i 10) (rowsOf r10_33) (0, 62655) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_33

private theorem p_direct_check_10_34 (hrows : RowsOK) :
    pieceOK 38511 39811 weights (fun i => rawEntry i 10) (rowsOf r10_34) (0, 793358) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_34

private theorem p_direct_check_10_35 (hrows : RowsOK) :
    pieceOK 39811 41168 weights (fun i => rawEntry i 10) (rowsOf r10_35) (0, 297787) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_35

private theorem p_direct_check_10_36 (hrows : RowsOK) :
    pieceOK 41168 42427 weights (fun i => rawEntry i 10) (rowsOf r10_36) (0, 41764) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_36

private theorem p_direct_check_10_37 (hrows : RowsOK) :
    pieceOK 42427 43709 weights (fun i => rawEntry i 10) (rowsOf r10_37) (0, 108767) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_37

private theorem p_direct_check_10_38 (hrows : RowsOK) :
    pieceOK 43709 45097 weights (fun i => rawEntry i 10) (rowsOf r10_38) (0, 232030) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_38

private theorem p_direct_check_10_39 (hrows : RowsOK) :
    pieceOK 45097 46431 weights (fun i => rawEntry i 10) (rowsOf r10_39) (0, 917646) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_39

private theorem p_direct_check_10_40 (hrows : RowsOK) :
    pieceOK 46431 47790 weights (fun i => rawEntry i 10) (rowsOf r10_40) (0, 709124) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_40

private theorem p_direct_check_10_41 (hrows : RowsOK) :
    pieceOK 47790 49151 weights (fun i => rawEntry i 10) (rowsOf r10_41) (0, 239194) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_41

private theorem p_direct_check_10_42 (hrows : RowsOK) :
    pieceOK 49151 50495 weights (fun i => rawEntry i 10) (rowsOf r10_42) (0, 110295) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_42

private theorem p_direct_check_10_43 (hrows : RowsOK) :
    pieceOK 50495 51881 weights (fun i => rawEntry i 10) (rowsOf r10_43) (0, 109635) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_43

private theorem p_direct_check_10_44 (hrows : RowsOK) :
    pieceOK 51881 53230 weights (fun i => rawEntry i 10) (rowsOf r10_44) (0, 663566) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_44

private theorem p_direct_check_10_45 (hrows : RowsOK) :
    pieceOK 53230 54659 weights (fun i => rawEntry i 10) (rowsOf r10_45) (0, 1001880) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_45

private theorem p_direct_check_10_46 (hrows : RowsOK) :
    pieceOK 54659 56023 weights (fun i => rawEntry i 10) (rowsOf r10_46) (0, 803848) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_46

private theorem p_direct_check_10_47 (hrows : RowsOK) :
    pieceOK 56023 57473 weights (fun i => rawEntry i 10) (rowsOf r10_47) (0, 488470) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_47

private theorem p_direct_check_10_48 (hrows : RowsOK) :
    pieceOK 57473 58920 weights (fun i => rawEntry i 10) (rowsOf r10_48) (0, 523796) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_48

private theorem p_direct_check_10_49 (hrows : RowsOK) :
    pieceOK 58920 60350 weights (fun i => rawEntry i 10) (rowsOf r10_49) (0, 320711) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_49

private theorem p_direct_check_10_50 (hrows : RowsOK) :
    pieceOK 60350 61779 weights (fun i => rawEntry i 10) (rowsOf r10_50) (0, 551606) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_50

private theorem p_direct_check_10_51 (hrows : RowsOK) :
    pieceOK 61779 63248 weights (fun i => rawEntry i 10) (rowsOf r10_51) (0, 378583) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_51

private theorem p_direct_check_10_52 (hrows : RowsOK) :
    pieceOK 63248 64710 weights (fun i => rawEntry i 10) (rowsOf r10_52) (0, 546245) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_52

private theorem p_direct_check_10_53 (hrows : RowsOK) :
    pieceOK 64710 66222 weights (fun i => rawEntry i 10) (rowsOf r10_53) (0, 777947) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_53

private theorem p_direct_check_10_54 (hrows : RowsOK) :
    pieceOK 66222 67690 weights (fun i => rawEntry i 10) (rowsOf r10_54) (0, 899872) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_54

private theorem p_direct_check_10_55 (hrows : RowsOK) :
    pieceOK 67690 69253 weights (fun i => rawEntry i 10) (rowsOf r10_55) (0, 938880) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_55

private theorem p_direct_check_10_56 (hrows : RowsOK) :
    pieceOK 69253 70790 weights (fun i => rawEntry i 10) (rowsOf r10_56) (0, 955057) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_56

private theorem p_direct_check_10_57 (hrows : RowsOK) :
    pieceOK 70790 72258 weights (fun i => rawEntry i 10) (rowsOf r10_57) (0, 1023053) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_57

private theorem p_direct_check_10_58 (hrows : RowsOK) :
    pieceOK 72258 73788 weights (fun i => rawEntry i 10) (rowsOf r10_58) (0, 817566) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_58

private theorem p_direct_check_10_59 (hrows : RowsOK) :
    pieceOK 73788 75352 weights (fun i => rawEntry i 10) (rowsOf r10_59) (0, 552184) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_59

private theorem p_direct_check_10_60 (hrows : RowsOK) :
    pieceOK 75352 76848 weights (fun i => rawEntry i 10) (rowsOf r10_60) (0, 10913) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_60

private theorem p_direct_check_10_61 (hrows : RowsOK) :
    pieceOK 76848 78355 weights (fun i => rawEntry i 10) (rowsOf r10_61) (0, 114454) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_61

private theorem p_direct_check_10_62 (hrows : RowsOK) :
    pieceOK 78355 79931 weights (fun i => rawEntry i 10) (rowsOf r10_62) (0, 703065) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_62

private theorem p_direct_check_10_63 (hrows : RowsOK) :
    pieceOK 79931 81429 weights (fun i => rawEntry i 10) (rowsOf r10_63) (0, 170663) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_63

private theorem p_direct_check_10_64 (hrows : RowsOK) :
    pieceOK 81429 83067 weights (fun i => rawEntry i 10) (rowsOf r10_64) (0, 119243) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_64

private theorem p_direct_check_10_65 (hrows : RowsOK) :
    pieceOK 83067 84622 weights (fun i => rawEntry i 10) (rowsOf r10_65) (0, 79852) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_65

private theorem p_direct_check_10_66 (hrows : RowsOK) :
    pieceOK 84622 86249 weights (fun i => rawEntry i 10) (rowsOf r10_66) (0, 1020133) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_66

private theorem p_direct_check_10_67 (hrows : RowsOK) :
    pieceOK 86249 87845 weights (fun i => rawEntry i 10) (rowsOf r10_67) (0, 241521) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_67

private theorem p_direct_check_10_68 (hrows : RowsOK) :
    pieceOK 87845 89386 weights (fun i => rawEntry i 10) (rowsOf r10_68) (0, 536971) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_68

private theorem p_direct_check_10_69 (hrows : RowsOK) :
    pieceOK 89386 90999 weights (fun i => rawEntry i 10) (rowsOf r10_69) (0, 528527) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_69

private theorem p_direct_check_10_70 (hrows : RowsOK) :
    pieceOK 90999 92650 weights (fun i => rawEntry i 10) (rowsOf r10_70) (0, 623000) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_70

private theorem p_direct_check_10_71 (hrows : RowsOK) :
    pieceOK 92650 94240 weights (fun i => rawEntry i 10) (rowsOf r10_71) (0, 460222) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_71

private theorem p_direct_check_10_72 (hrows : RowsOK) :
    pieceOK 94240 95893 weights (fun i => rawEntry i 10) (rowsOf r10_72) (0, 497237) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_72

private theorem p_direct_check_10_73 (hrows : RowsOK) :
    pieceOK 95893 97610 weights (fun i => rawEntry i 10) (rowsOf r10_73) (0, 439558) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_73

private theorem p_direct_check_10_74 (hrows : RowsOK) :
    pieceOK 97610 99273 weights (fun i => rawEntry i 10) (rowsOf r10_74) (0, 930854) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_74

private theorem p_direct_check_10_75 (hrows : RowsOK) :
    pieceOK 99273 101002 weights (fun i => rawEntry i 10) (rowsOf r10_75) (0, 966087) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_75

private theorem p_direct_check_10_76 (hrows : RowsOK) :
    pieceOK 101002 102682 weights (fun i => rawEntry i 10) (rowsOf r10_76) (0, 761544) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_76

private theorem p_direct_check_10_77 (hrows : RowsOK) :
    pieceOK 102682 104395 weights (fun i => rawEntry i 10) (rowsOf r10_77) (0, 751383) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_77

private theorem p_direct_check_10_78 (hrows : RowsOK) :
    pieceOK 104395 106127 weights (fun i => rawEntry i 10) (rowsOf r10_78) (0, 361505) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_78

private theorem p_direct_check_10_79 (hrows : RowsOK) :
    pieceOK 106127 107889 weights (fun i => rawEntry i 10) (rowsOf r10_79) (0, 639716) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_79

private theorem p_direct_check_10_80 (hrows : RowsOK) :
    pieceOK 107889 109673 weights (fun i => rawEntry i 10) (rowsOf r10_80) (0, 915787) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_80

private theorem p_direct_check_10_81 (hrows : RowsOK) :
    pieceOK 109673 111339 weights (fun i => rawEntry i 10) (rowsOf r10_81) (0, 745050) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_81

private theorem p_direct_check_10_82 (hrows : RowsOK) :
    pieceOK 111339 113108 weights (fun i => rawEntry i 10) (rowsOf r10_82) (0, 321514) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_82

private theorem p_direct_check_10_83 (hrows : RowsOK) :
    pieceOK 113108 114818 weights (fun i => rawEntry i 10) (rowsOf r10_83) (0, 231292) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_83

private theorem p_direct_check_10_84 (hrows : RowsOK) :
    pieceOK 114818 116590 weights (fun i => rawEntry i 10) (rowsOf r10_84) (0, 932737) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_84

private theorem p_direct_check_10_85 (hrows : RowsOK) :
    pieceOK 116590 118445 weights (fun i => rawEntry i 10) (rowsOf r10_85) (0, 804244) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_85

private theorem p_direct_check_10_86 (hrows : RowsOK) :
    pieceOK 118445 120219 weights (fun i => rawEntry i 10) (rowsOf r10_86) (0, 442067) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_86

private theorem p_direct_check_10_87 (hrows : RowsOK) :
    pieceOK 120219 121998 weights (fun i => rawEntry i 10) (rowsOf r10_87) (0, 659794) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_87

private theorem p_direct_check_10_88 (hrows : RowsOK) :
    pieceOK 121998 123803 weights (fun i => rawEntry i 10) (rowsOf r10_88) (0, 254900) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_88

private theorem p_direct_check_10_89 (hrows : RowsOK) :
    pieceOK 123803 125718 weights (fun i => rawEntry i 10) (rowsOf r10_89) (0, 846145) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_89

private theorem p_direct_check_10_90 (hrows : RowsOK) :
    pieceOK 125718 127556 weights (fun i => rawEntry i 10) (rowsOf r10_90) (0, 674422) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_90

private theorem p_direct_check_10_91 (hrows : RowsOK) :
    pieceOK 127556 129368 weights (fun i => rawEntry i 10) (rowsOf r10_91) (0, 62084) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_91

private theorem p_direct_check_10_92 (hrows : RowsOK) :
    pieceOK 129368 131307 weights (fun i => rawEntry i 10) (rowsOf r10_92) (0, 490673) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_92

private theorem p_direct_check_10_93 (hrows : RowsOK) :
    pieceOK 131307 133171 weights (fun i => rawEntry i 10) (rowsOf r10_93) (0, 697597) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_93

private theorem p_direct_check_10_94 (hrows : RowsOK) :
    pieceOK 133171 149155 weights (fun i => rawEntry i 10) (rowsOf r10_94) (0, 1004026) 192 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_10_94

private theorem combine_10_0 (hrows : RowsOK) :
    pieceOK 0 1936 weights (fun i => rawEntry i 10) (rowsOf (r10_0 ++ r10_1)) (0, 143790) 1408 = true :=
  pieceOK_join_map (start := 0) (mid := 971) (stop := 1936)
    (f := rowOf) (rs := r10_0) (ss := r10_1)
    (a := (0, 937032)) (b := (0, 818662)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_0 hrows) (p_direct_check_10_1 hrows)

private theorem combine_10_1 (hrows : RowsOK) :
    pieceOK 2925 4929 weights (fun i => rawEntry i 10) (rowsOf (r10_3 ++ r10_4)) (0, 57111) 1408 = true :=
  pieceOK_join_map (start := 2925) (mid := 3907) (stop := 4929)
    (f := rowOf) (rs := r10_3) (ss := r10_4)
    (a := (0, 605662)) (b := (0, 647881)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_3 hrows) (p_direct_check_10_4 hrows)

private theorem combine_10_2 (hrows : RowsOK) :
    pieceOK 1936 4929 weights (fun i => rawEntry i 10) (rowsOf (r10_2 ++ (r10_3 ++ r10_4))) (0, 153445) 2112 = true :=
  pieceOK_join_map (start := 1936) (mid := 2925) (stop := 4929)
    (f := rowOf) (rs := r10_2) (ss := (r10_3 ++ r10_4))
    (a := (0, 166002)) (b := (0, 57111)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_2 hrows) (combine_10_1 hrows)

private theorem combine_10_3 (hrows : RowsOK) :
    pieceOK 0 4929 weights (fun i => rawEntry i 10) (rowsOf ((r10_0 ++ r10_1) ++ (r10_2 ++ (r10_3 ++ r10_4)))) (0, 26315) 3520 = true :=
  pieceOK_join_map (start := 0) (mid := 1936) (stop := 4929)
    (f := rowOf) (rs := (r10_0 ++ r10_1)) (ss := (r10_2 ++ (r10_3 ++ r10_4)))
    (a := (0, 143790)) (b := (0, 153445)) (k := 1408) (l := 2112)
    (by decide) (by decide) (combine_10_0 hrows) (combine_10_2 hrows)

private theorem combine_10_4 (hrows : RowsOK) :
    pieceOK 5952 8017 weights (fun i => rawEntry i 10) (rowsOf (r10_6 ++ r10_7)) (0, 116953) 1408 = true :=
  pieceOK_join_map (start := 5952) (mid := 7004) (stop := 8017)
    (f := rowOf) (rs := r10_6) (ss := r10_7)
    (a := (0, 666361)) (b := (0, 778784)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_6 hrows) (p_direct_check_10_7 hrows)

private theorem combine_10_5 (hrows : RowsOK) :
    pieceOK 4929 8017 weights (fun i => rawEntry i 10) (rowsOf (r10_5 ++ (r10_6 ++ r10_7))) (0, 365368) 2112 = true :=
  pieceOK_join_map (start := 4929) (mid := 5952) (stop := 8017)
    (f := rowOf) (rs := r10_5) (ss := (r10_6 ++ r10_7))
    (a := (0, 285665)) (b := (0, 116953)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_5 hrows) (combine_10_4 hrows)

private theorem combine_10_6 (hrows : RowsOK) :
    pieceOK 9090 11261 weights (fun i => rawEntry i 10) (rowsOf (r10_9 ++ r10_10)) (0, 506995) 1408 = true :=
  pieceOK_join_map (start := 9090) (mid := 10176) (stop := 11261)
    (f := rowOf) (rs := r10_9) (ss := r10_10)
    (a := (0, 785329)) (b := (0, 804802)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_9 hrows) (p_direct_check_10_10 hrows)

private theorem combine_10_7 (hrows : RowsOK) :
    pieceOK 8017 11261 weights (fun i => rawEntry i 10) (rowsOf (r10_8 ++ (r10_9 ++ r10_10))) (0, 796941) 2112 = true :=
  pieceOK_join_map (start := 8017) (mid := 9090) (stop := 11261)
    (f := rowOf) (rs := r10_8) (ss := (r10_9 ++ r10_10))
    (a := (0, 759166)) (b := (0, 506995)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_8 hrows) (combine_10_6 hrows)

private theorem combine_10_8 (hrows : RowsOK) :
    pieceOK 4929 11261 weights (fun i => rawEntry i 10) (rowsOf ((r10_5 ++ (r10_6 ++ r10_7)) ++ (r10_8 ++ (r10_9 ++ r10_10)))) (0, 637493) 4224 = true :=
  pieceOK_join_map (start := 4929) (mid := 8017) (stop := 11261)
    (f := rowOf) (rs := (r10_5 ++ (r10_6 ++ r10_7))) (ss := (r10_8 ++ (r10_9 ++ r10_10)))
    (a := (0, 365368)) (b := (0, 796941)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_5 hrows) (combine_10_7 hrows)

private theorem combine_10_9 (hrows : RowsOK) :
    pieceOK 0 11261 weights (fun i => rawEntry i 10) (rowsOf (((r10_0 ++ r10_1) ++ (r10_2 ++ (r10_3 ++ r10_4))) ++ ((r10_5 ++ (r10_6 ++ r10_7)) ++ (r10_8 ++ (r10_9 ++ r10_10))))) (0, 646398) 7744 = true :=
  pieceOK_join_map (start := 0) (mid := 4929) (stop := 11261)
    (f := rowOf) (rs := ((r10_0 ++ r10_1) ++ (r10_2 ++ (r10_3 ++ r10_4)))) (ss := ((r10_5 ++ (r10_6 ++ r10_7)) ++ (r10_8 ++ (r10_9 ++ r10_10))))
    (a := (0, 26315)) (b := (0, 637493)) (k := 3520) (l := 4224)
    (by decide) (by decide) (combine_10_3 hrows) (combine_10_8 hrows)

private theorem combine_10_10 (hrows : RowsOK) :
    pieceOK 12334 14464 weights (fun i => rawEntry i 10) (rowsOf (r10_12 ++ r10_13)) (0, 794656) 1408 = true :=
  pieceOK_join_map (start := 12334) (mid := 13399) (stop := 14464)
    (f := rowOf) (rs := r10_12) (ss := r10_13)
    (a := (0, 727758)) (b := (0, 473838)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_12 hrows) (p_direct_check_10_13 hrows)

private theorem combine_10_11 (hrows : RowsOK) :
    pieceOK 11261 14464 weights (fun i => rawEntry i 10) (rowsOf (r10_11 ++ (r10_12 ++ r10_13))) (0, 585745) 2112 = true :=
  pieceOK_join_map (start := 11261) (mid := 12334) (stop := 14464)
    (f := rowOf) (rs := r10_11) (ss := (r10_12 ++ r10_13))
    (a := (0, 315441)) (b := (0, 794656)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_11 hrows) (combine_10_10 hrows)

private theorem combine_10_12 (hrows : RowsOK) :
    pieceOK 15574 17843 weights (fun i => rawEntry i 10) (rowsOf (r10_15 ++ r10_16)) (0, 712176) 1408 = true :=
  pieceOK_join_map (start := 15574) (mid := 16698) (stop := 17843)
    (f := rowOf) (rs := r10_15) (ss := r10_16)
    (a := (0, 596743)) (b := (0, 247543)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_15 hrows) (p_direct_check_10_16 hrows)

private theorem combine_10_13 (hrows : RowsOK) :
    pieceOK 14464 17843 weights (fun i => rawEntry i 10) (rowsOf (r10_14 ++ (r10_15 ++ r10_16))) (0, 914251) 2112 = true :=
  pieceOK_join_map (start := 14464) (mid := 15574) (stop := 17843)
    (f := rowOf) (rs := r10_14) (ss := (r10_15 ++ r10_16))
    (a := (0, 470715)) (b := (0, 712176)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_14 hrows) (combine_10_12 hrows)

private theorem combine_10_14 (hrows : RowsOK) :
    pieceOK 11261 17843 weights (fun i => rawEntry i 10) (rowsOf ((r10_11 ++ (r10_12 ++ r10_13)) ++ (r10_14 ++ (r10_15 ++ r10_16)))) (0, 328538) 4224 = true :=
  pieceOK_join_map (start := 11261) (mid := 14464) (stop := 17843)
    (f := rowOf) (rs := (r10_11 ++ (r10_12 ++ r10_13))) (ss := (r10_14 ++ (r10_15 ++ r10_16)))
    (a := (0, 585745)) (b := (0, 914251)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_11 hrows) (combine_10_13 hrows)

private theorem combine_10_15 (hrows : RowsOK) :
    pieceOK 18990 21312 weights (fun i => rawEntry i 10) (rowsOf (r10_18 ++ r10_19)) (0, 718956) 1408 = true :=
  pieceOK_join_map (start := 18990) (mid := 20166) (stop := 21312)
    (f := rowOf) (rs := r10_18) (ss := r10_19)
    (a := (0, 427224)) (b := (0, 818356)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_18 hrows) (p_direct_check_10_19 hrows)

private theorem combine_10_16 (hrows : RowsOK) :
    pieceOK 17843 21312 weights (fun i => rawEntry i 10) (rowsOf (r10_17 ++ (r10_18 ++ r10_19))) (0, 31999) 2112 = true :=
  pieceOK_join_map (start := 17843) (mid := 18990) (stop := 21312)
    (f := rowOf) (rs := r10_17) (ss := (r10_18 ++ r10_19))
    (a := (0, 689299)) (b := (0, 718956)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_17 hrows) (combine_10_15 hrows)

private theorem combine_10_17 (hrows : RowsOK) :
    pieceOK 22508 24877 weights (fun i => rawEntry i 10) (rowsOf (r10_21 ++ r10_22)) (0, 620199) 1408 = true :=
  pieceOK_join_map (start := 22508) (mid := 23689) (stop := 24877)
    (f := rowOf) (rs := r10_21) (ss := r10_22)
    (a := (0, 927692)) (b := (0, 479595)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_21 hrows) (p_direct_check_10_22 hrows)

private theorem combine_10_18 (hrows : RowsOK) :
    pieceOK 21312 24877 weights (fun i => rawEntry i 10) (rowsOf (r10_20 ++ (r10_21 ++ r10_22))) (0, 216561) 2112 = true :=
  pieceOK_join_map (start := 21312) (mid := 22508) (stop := 24877)
    (f := rowOf) (rs := r10_20) (ss := (r10_21 ++ r10_22))
    (a := (0, 670550)) (b := (0, 620199)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_20 hrows) (combine_10_17 hrows)

private theorem combine_10_19 (hrows : RowsOK) :
    pieceOK 17843 24877 weights (fun i => rawEntry i 10) (rowsOf ((r10_17 ++ (r10_18 ++ r10_19)) ++ (r10_20 ++ (r10_21 ++ r10_22)))) (0, 209166) 4224 = true :=
  pieceOK_join_map (start := 17843) (mid := 21312) (stop := 24877)
    (f := rowOf) (rs := (r10_17 ++ (r10_18 ++ r10_19))) (ss := (r10_20 ++ (r10_21 ++ r10_22)))
    (a := (0, 31999)) (b := (0, 216561)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_16 hrows) (combine_10_18 hrows)

private theorem combine_10_20 (hrows : RowsOK) :
    pieceOK 11261 24877 weights (fun i => rawEntry i 10) (rowsOf (((r10_11 ++ (r10_12 ++ r10_13)) ++ (r10_14 ++ (r10_15 ++ r10_16))) ++ ((r10_17 ++ (r10_18 ++ r10_19)) ++ (r10_20 ++ (r10_21 ++ r10_22))))) (0, 406100) 8448 = true :=
  pieceOK_join_map (start := 11261) (mid := 17843) (stop := 24877)
    (f := rowOf) (rs := ((r10_11 ++ (r10_12 ++ r10_13)) ++ (r10_14 ++ (r10_15 ++ r10_16)))) (ss := ((r10_17 ++ (r10_18 ++ r10_19)) ++ (r10_20 ++ (r10_21 ++ r10_22))))
    (a := (0, 328538)) (b := (0, 209166)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_10_14 hrows) (combine_10_19 hrows)

private theorem combine_10_21 (hrows : RowsOK) :
    pieceOK 0 24877 weights (fun i => rawEntry i 10) (rowsOf ((((r10_0 ++ r10_1) ++ (r10_2 ++ (r10_3 ++ r10_4))) ++ ((r10_5 ++ (r10_6 ++ r10_7)) ++ (r10_8 ++ (r10_9 ++ r10_10)))) ++ (((r10_11 ++ (r10_12 ++ r10_13)) ++ (r10_14 ++ (r10_15 ++ r10_16))) ++ ((r10_17 ++ (r10_18 ++ r10_19)) ++ (r10_20 ++ (r10_21 ++ r10_22)))))) (0, 1044138) 16192 = true :=
  pieceOK_join_map (start := 0) (mid := 11261) (stop := 24877)
    (f := rowOf) (rs := (((r10_0 ++ r10_1) ++ (r10_2 ++ (r10_3 ++ r10_4))) ++ ((r10_5 ++ (r10_6 ++ r10_7)) ++ (r10_8 ++ (r10_9 ++ r10_10))))) (ss := (((r10_11 ++ (r10_12 ++ r10_13)) ++ (r10_14 ++ (r10_15 ++ r10_16))) ++ ((r10_17 ++ (r10_18 ++ r10_19)) ++ (r10_20 ++ (r10_21 ++ r10_22)))))
    (a := (0, 646398)) (b := (0, 406100)) (k := 7744) (l := 8448)
    (by decide) (by decide) (combine_10_9 hrows) (combine_10_20 hrows)

private theorem combine_10_22 (hrows : RowsOK) :
    pieceOK 26039 28458 weights (fun i => rawEntry i 10) (rowsOf (r10_24 ++ r10_25)) (0, 1022707) 1408 = true :=
  pieceOK_join_map (start := 26039) (mid := 27228) (stop := 28458)
    (f := rowOf) (rs := r10_24) (ss := r10_25)
    (a := (0, 1025291)) (b := (0, 16376)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_24 hrows) (p_direct_check_10_25 hrows)

private theorem combine_10_23 (hrows : RowsOK) :
    pieceOK 24877 28458 weights (fun i => rawEntry i 10) (rowsOf (r10_23 ++ (r10_24 ++ r10_25))) (0, 321743) 2112 = true :=
  pieceOK_join_map (start := 24877) (mid := 26039) (stop := 28458)
    (f := rowOf) (rs := r10_23) (ss := (r10_24 ++ r10_25))
    (a := (0, 750140)) (b := (0, 1022707)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_23 hrows) (combine_10_22 hrows)

private theorem combine_10_24 (hrows : RowsOK) :
    pieceOK 29637 32174 weights (fun i => rawEntry i 10) (rowsOf (r10_27 ++ r10_28)) (0, 65792) 1408 = true :=
  pieceOK_join_map (start := 29637) (mid := 30894) (stop := 32174)
    (f := rowOf) (rs := r10_27) (ss := r10_28)
    (a := (0, 40969)) (b := (0, 106761)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_27 hrows) (p_direct_check_10_28 hrows)

private theorem combine_10_25 (hrows : RowsOK) :
    pieceOK 28458 32174 weights (fun i => rawEntry i 10) (rowsOf (r10_26 ++ (r10_27 ++ r10_28))) (0, 567913) 2112 = true :=
  pieceOK_join_map (start := 28458) (mid := 29637) (stop := 32174)
    (f := rowOf) (rs := r10_26) (ss := (r10_27 ++ r10_28))
    (a := (0, 633705)) (b := (0, 65792)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_26 hrows) (combine_10_24 hrows)

private theorem combine_10_26 (hrows : RowsOK) :
    pieceOK 24877 32174 weights (fun i => rawEntry i 10) (rowsOf ((r10_23 ++ (r10_24 ++ r10_25)) ++ (r10_26 ++ (r10_27 ++ r10_28)))) (0, 803494) 4224 = true :=
  pieceOK_join_map (start := 24877) (mid := 28458) (stop := 32174)
    (f := rowOf) (rs := (r10_23 ++ (r10_24 ++ r10_25))) (ss := (r10_26 ++ (r10_27 ++ r10_28)))
    (a := (0, 321743)) (b := (0, 567913)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_23 hrows) (combine_10_25 hrows)

private theorem combine_10_27 (hrows : RowsOK) :
    pieceOK 33471 35993 weights (fun i => rawEntry i 10) (rowsOf (r10_30 ++ r10_31)) (0, 175433) 1408 = true :=
  pieceOK_join_map (start := 33471) (mid := 34707) (stop := 35993)
    (f := rowOf) (rs := r10_30) (ss := r10_31)
    (a := (0, 146430)) (b := (0, 38583)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_30 hrows) (p_direct_check_10_31 hrows)

private theorem combine_10_28 (hrows : RowsOK) :
    pieceOK 32174 35993 weights (fun i => rawEntry i 10) (rowsOf (r10_29 ++ (r10_30 ++ r10_31))) (0, 726209) 2112 = true :=
  pieceOK_join_map (start := 32174) (mid := 33471) (stop := 35993)
    (f := rowOf) (rs := r10_29) (ss := (r10_30 ++ r10_31))
    (a := (0, 637320)) (b := (0, 175433)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_29 hrows) (combine_10_27 hrows)

private theorem combine_10_29 (hrows : RowsOK) :
    pieceOK 37243 39811 weights (fun i => rawEntry i 10) (rowsOf (r10_33 ++ r10_34)) (0, 847793) 1408 = true :=
  pieceOK_join_map (start := 37243) (mid := 38511) (stop := 39811)
    (f := rowOf) (rs := r10_33) (ss := r10_34)
    (a := (0, 62655)) (b := (0, 793358)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_33 hrows) (p_direct_check_10_34 hrows)

private theorem combine_10_30 (hrows : RowsOK) :
    pieceOK 35993 39811 weights (fun i => rawEntry i 10) (rowsOf (r10_32 ++ (r10_33 ++ r10_34))) (0, 176859) 2112 = true :=
  pieceOK_join_map (start := 35993) (mid := 37243) (stop := 39811)
    (f := rowOf) (rs := r10_32) (ss := (r10_33 ++ r10_34))
    (a := (0, 941418)) (b := (0, 847793)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_32 hrows) (combine_10_29 hrows)

private theorem combine_10_31 (hrows : RowsOK) :
    pieceOK 32174 39811 weights (fun i => rawEntry i 10) (rowsOf ((r10_29 ++ (r10_30 ++ r10_31)) ++ (r10_32 ++ (r10_33 ++ r10_34)))) (0, 632346) 4224 = true :=
  pieceOK_join_map (start := 32174) (mid := 35993) (stop := 39811)
    (f := rowOf) (rs := (r10_29 ++ (r10_30 ++ r10_31))) (ss := (r10_32 ++ (r10_33 ++ r10_34)))
    (a := (0, 726209)) (b := (0, 176859)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_28 hrows) (combine_10_30 hrows)

private theorem combine_10_32 (hrows : RowsOK) :
    pieceOK 24877 39811 weights (fun i => rawEntry i 10) (rowsOf (((r10_23 ++ (r10_24 ++ r10_25)) ++ (r10_26 ++ (r10_27 ++ r10_28))) ++ ((r10_29 ++ (r10_30 ++ r10_31)) ++ (r10_32 ++ (r10_33 ++ r10_34))))) (0, 386236) 8448 = true :=
  pieceOK_join_map (start := 24877) (mid := 32174) (stop := 39811)
    (f := rowOf) (rs := ((r10_23 ++ (r10_24 ++ r10_25)) ++ (r10_26 ++ (r10_27 ++ r10_28)))) (ss := ((r10_29 ++ (r10_30 ++ r10_31)) ++ (r10_32 ++ (r10_33 ++ r10_34))))
    (a := (0, 803494)) (b := (0, 632346)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_10_26 hrows) (combine_10_31 hrows)

private theorem combine_10_33 (hrows : RowsOK) :
    pieceOK 41168 43709 weights (fun i => rawEntry i 10) (rowsOf (r10_36 ++ r10_37)) (0, 68603) 1408 = true :=
  pieceOK_join_map (start := 41168) (mid := 42427) (stop := 43709)
    (f := rowOf) (rs := r10_36) (ss := r10_37)
    (a := (0, 41764)) (b := (0, 108767)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_36 hrows) (p_direct_check_10_37 hrows)

private theorem combine_10_34 (hrows : RowsOK) :
    pieceOK 39811 43709 weights (fun i => rawEntry i 10) (rowsOf (r10_35 ++ (r10_36 ++ r10_37))) (0, 360640) 2112 = true :=
  pieceOK_join_map (start := 39811) (mid := 41168) (stop := 43709)
    (f := rowOf) (rs := r10_35) (ss := (r10_36 ++ r10_37))
    (a := (0, 297787)) (b := (0, 68603)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_35 hrows) (combine_10_33 hrows)

private theorem combine_10_35 (hrows : RowsOK) :
    pieceOK 45097 47790 weights (fun i => rawEntry i 10) (rowsOf (r10_39 ++ r10_40)) (0, 316042) 1408 = true :=
  pieceOK_join_map (start := 45097) (mid := 46431) (stop := 47790)
    (f := rowOf) (rs := r10_39) (ss := r10_40)
    (a := (0, 917646)) (b := (0, 709124)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_39 hrows) (p_direct_check_10_40 hrows)

private theorem combine_10_36 (hrows : RowsOK) :
    pieceOK 43709 47790 weights (fun i => rawEntry i 10) (rowsOf (r10_38 ++ (r10_39 ++ r10_40))) (0, 481492) 2112 = true :=
  pieceOK_join_map (start := 43709) (mid := 45097) (stop := 47790)
    (f := rowOf) (rs := r10_38) (ss := (r10_39 ++ r10_40))
    (a := (0, 232030)) (b := (0, 316042)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_38 hrows) (combine_10_35 hrows)

private theorem combine_10_37 (hrows : RowsOK) :
    pieceOK 39811 47790 weights (fun i => rawEntry i 10) (rowsOf ((r10_35 ++ (r10_36 ++ r10_37)) ++ (r10_38 ++ (r10_39 ++ r10_40)))) (0, 186388) 4224 = true :=
  pieceOK_join_map (start := 39811) (mid := 43709) (stop := 47790)
    (f := rowOf) (rs := (r10_35 ++ (r10_36 ++ r10_37))) (ss := (r10_38 ++ (r10_39 ++ r10_40)))
    (a := (0, 360640)) (b := (0, 481492)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_34 hrows) (combine_10_36 hrows)

private theorem combine_10_38 (hrows : RowsOK) :
    pieceOK 49151 51881 weights (fun i => rawEntry i 10) (rowsOf (r10_42 ++ r10_43)) (0, 660) 1408 = true :=
  pieceOK_join_map (start := 49151) (mid := 50495) (stop := 51881)
    (f := rowOf) (rs := r10_42) (ss := r10_43)
    (a := (0, 110295)) (b := (0, 109635)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_42 hrows) (p_direct_check_10_43 hrows)

private theorem combine_10_39 (hrows : RowsOK) :
    pieceOK 47790 51881 weights (fun i => rawEntry i 10) (rowsOf (r10_41 ++ (r10_42 ++ r10_43))) (0, 238798) 2112 = true :=
  pieceOK_join_map (start := 47790) (mid := 49151) (stop := 51881)
    (f := rowOf) (rs := r10_41) (ss := (r10_42 ++ r10_43))
    (a := (0, 239194)) (b := (0, 660)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_41 hrows) (combine_10_38 hrows)

private theorem combine_10_40 (hrows : RowsOK) :
    pieceOK 53230 56023 weights (fun i => rawEntry i 10) (rowsOf (r10_45 ++ r10_46)) (0, 200080) 1408 = true :=
  pieceOK_join_map (start := 53230) (mid := 54659) (stop := 56023)
    (f := rowOf) (rs := r10_45) (ss := r10_46)
    (a := (0, 1001880)) (b := (0, 803848)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_45 hrows) (p_direct_check_10_46 hrows)

private theorem combine_10_41 (hrows : RowsOK) :
    pieceOK 51881 56023 weights (fun i => rawEntry i 10) (rowsOf (r10_44 ++ (r10_45 ++ r10_46))) (0, 601502) 2112 = true :=
  pieceOK_join_map (start := 51881) (mid := 53230) (stop := 56023)
    (f := rowOf) (rs := r10_44) (ss := (r10_45 ++ r10_46))
    (a := (0, 663566)) (b := (0, 200080)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_44 hrows) (combine_10_40 hrows)

private theorem combine_10_42 (hrows : RowsOK) :
    pieceOK 47790 56023 weights (fun i => rawEntry i 10) (rowsOf ((r10_41 ++ (r10_42 ++ r10_43)) ++ (r10_44 ++ (r10_45 ++ r10_46)))) (0, 690512) 4224 = true :=
  pieceOK_join_map (start := 47790) (mid := 51881) (stop := 56023)
    (f := rowOf) (rs := (r10_41 ++ (r10_42 ++ r10_43))) (ss := (r10_44 ++ (r10_45 ++ r10_46)))
    (a := (0, 238798)) (b := (0, 601502)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_39 hrows) (combine_10_41 hrows)

private theorem combine_10_43 (hrows : RowsOK) :
    pieceOK 39811 56023 weights (fun i => rawEntry i 10) (rowsOf (((r10_35 ++ (r10_36 ++ r10_37)) ++ (r10_38 ++ (r10_39 ++ r10_40))) ++ ((r10_41 ++ (r10_42 ++ r10_43)) ++ (r10_44 ++ (r10_45 ++ r10_46))))) (0, 545092) 8448 = true :=
  pieceOK_join_map (start := 39811) (mid := 47790) (stop := 56023)
    (f := rowOf) (rs := ((r10_35 ++ (r10_36 ++ r10_37)) ++ (r10_38 ++ (r10_39 ++ r10_40)))) (ss := ((r10_41 ++ (r10_42 ++ r10_43)) ++ (r10_44 ++ (r10_45 ++ r10_46))))
    (a := (0, 186388)) (b := (0, 690512)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_10_37 hrows) (combine_10_42 hrows)

private theorem combine_10_44 (hrows : RowsOK) :
    pieceOK 24877 56023 weights (fun i => rawEntry i 10) (rowsOf ((((r10_23 ++ (r10_24 ++ r10_25)) ++ (r10_26 ++ (r10_27 ++ r10_28))) ++ ((r10_29 ++ (r10_30 ++ r10_31)) ++ (r10_32 ++ (r10_33 ++ r10_34)))) ++ (((r10_35 ++ (r10_36 ++ r10_37)) ++ (r10_38 ++ (r10_39 ++ r10_40))) ++ ((r10_41 ++ (r10_42 ++ r10_43)) ++ (r10_44 ++ (r10_45 ++ r10_46)))))) (0, 898552) 16896 = true :=
  pieceOK_join_map (start := 24877) (mid := 39811) (stop := 56023)
    (f := rowOf) (rs := (((r10_23 ++ (r10_24 ++ r10_25)) ++ (r10_26 ++ (r10_27 ++ r10_28))) ++ ((r10_29 ++ (r10_30 ++ r10_31)) ++ (r10_32 ++ (r10_33 ++ r10_34))))) (ss := (((r10_35 ++ (r10_36 ++ r10_37)) ++ (r10_38 ++ (r10_39 ++ r10_40))) ++ ((r10_41 ++ (r10_42 ++ r10_43)) ++ (r10_44 ++ (r10_45 ++ r10_46)))))
    (a := (0, 386236)) (b := (0, 545092)) (k := 8448) (l := 8448)
    (by decide) (by decide) (combine_10_32 hrows) (combine_10_43 hrows)

private theorem combine_10_45 (hrows : RowsOK) :
    pieceOK 0 56023 weights (fun i => rawEntry i 10) (rowsOf (((((r10_0 ++ r10_1) ++ (r10_2 ++ (r10_3 ++ r10_4))) ++ ((r10_5 ++ (r10_6 ++ r10_7)) ++ (r10_8 ++ (r10_9 ++ r10_10)))) ++ (((r10_11 ++ (r10_12 ++ r10_13)) ++ (r10_14 ++ (r10_15 ++ r10_16))) ++ ((r10_17 ++ (r10_18 ++ r10_19)) ++ (r10_20 ++ (r10_21 ++ r10_22))))) ++ ((((r10_23 ++ (r10_24 ++ r10_25)) ++ (r10_26 ++ (r10_27 ++ r10_28))) ++ ((r10_29 ++ (r10_30 ++ r10_31)) ++ (r10_32 ++ (r10_33 ++ r10_34)))) ++ (((r10_35 ++ (r10_36 ++ r10_37)) ++ (r10_38 ++ (r10_39 ++ r10_40))) ++ ((r10_41 ++ (r10_42 ++ r10_43)) ++ (r10_44 ++ (r10_45 ++ r10_46))))))) (0, 154450) 33088 = true :=
  pieceOK_join_map (start := 0) (mid := 24877) (stop := 56023)
    (f := rowOf) (rs := ((((r10_0 ++ r10_1) ++ (r10_2 ++ (r10_3 ++ r10_4))) ++ ((r10_5 ++ (r10_6 ++ r10_7)) ++ (r10_8 ++ (r10_9 ++ r10_10)))) ++ (((r10_11 ++ (r10_12 ++ r10_13)) ++ (r10_14 ++ (r10_15 ++ r10_16))) ++ ((r10_17 ++ (r10_18 ++ r10_19)) ++ (r10_20 ++ (r10_21 ++ r10_22)))))) (ss := ((((r10_23 ++ (r10_24 ++ r10_25)) ++ (r10_26 ++ (r10_27 ++ r10_28))) ++ ((r10_29 ++ (r10_30 ++ r10_31)) ++ (r10_32 ++ (r10_33 ++ r10_34)))) ++ (((r10_35 ++ (r10_36 ++ r10_37)) ++ (r10_38 ++ (r10_39 ++ r10_40))) ++ ((r10_41 ++ (r10_42 ++ r10_43)) ++ (r10_44 ++ (r10_45 ++ r10_46))))))
    (a := (0, 1044138)) (b := (0, 898552)) (k := 16192) (l := 16896)
    (by decide) (by decide) (combine_10_21 hrows) (combine_10_44 hrows)

private theorem combine_10_46 (hrows : RowsOK) :
    pieceOK 57473 60350 weights (fun i => rawEntry i 10) (rowsOf (r10_48 ++ r10_49)) (0, 203475) 1408 = true :=
  pieceOK_join_map (start := 57473) (mid := 58920) (stop := 60350)
    (f := rowOf) (rs := r10_48) (ss := r10_49)
    (a := (0, 523796)) (b := (0, 320711)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_48 hrows) (p_direct_check_10_49 hrows)

private theorem combine_10_47 (hrows : RowsOK) :
    pieceOK 56023 60350 weights (fun i => rawEntry i 10) (rowsOf (r10_47 ++ (r10_48 ++ r10_49))) (0, 290501) 2112 = true :=
  pieceOK_join_map (start := 56023) (mid := 57473) (stop := 60350)
    (f := rowOf) (rs := r10_47) (ss := (r10_48 ++ r10_49))
    (a := (0, 488470)) (b := (0, 203475)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_47 hrows) (combine_10_46 hrows)

private theorem combine_10_48 (hrows : RowsOK) :
    pieceOK 61779 64710 weights (fun i => rawEntry i 10) (rowsOf (r10_51 ++ r10_52)) (0, 889618) 1408 = true :=
  pieceOK_join_map (start := 61779) (mid := 63248) (stop := 64710)
    (f := rowOf) (rs := r10_51) (ss := r10_52)
    (a := (0, 378583)) (b := (0, 546245)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_51 hrows) (p_direct_check_10_52 hrows)

private theorem combine_10_49 (hrows : RowsOK) :
    pieceOK 60350 64710 weights (fun i => rawEntry i 10) (rowsOf (r10_50 ++ (r10_51 ++ r10_52))) (0, 391588) 2112 = true :=
  pieceOK_join_map (start := 60350) (mid := 61779) (stop := 64710)
    (f := rowOf) (rs := r10_50) (ss := (r10_51 ++ r10_52))
    (a := (0, 551606)) (b := (0, 889618)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_50 hrows) (combine_10_48 hrows)

private theorem combine_10_50 (hrows : RowsOK) :
    pieceOK 56023 64710 weights (fun i => rawEntry i 10) (rowsOf ((r10_47 ++ (r10_48 ++ r10_49)) ++ (r10_50 ++ (r10_51 ++ r10_52)))) (0, 104289) 4224 = true :=
  pieceOK_join_map (start := 56023) (mid := 60350) (stop := 64710)
    (f := rowOf) (rs := (r10_47 ++ (r10_48 ++ r10_49))) (ss := (r10_50 ++ (r10_51 ++ r10_52)))
    (a := (0, 290501)) (b := (0, 391588)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_47 hrows) (combine_10_49 hrows)

private theorem combine_10_51 (hrows : RowsOK) :
    pieceOK 66222 69253 weights (fun i => rawEntry i 10) (rowsOf (r10_54 ++ r10_55)) (0, 256160) 1408 = true :=
  pieceOK_join_map (start := 66222) (mid := 67690) (stop := 69253)
    (f := rowOf) (rs := r10_54) (ss := r10_55)
    (a := (0, 899872)) (b := (0, 938880)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_54 hrows) (p_direct_check_10_55 hrows)

private theorem combine_10_52 (hrows : RowsOK) :
    pieceOK 64710 69253 weights (fun i => rawEntry i 10) (rowsOf (r10_53 ++ (r10_54 ++ r10_55))) (0, 538235) 2112 = true :=
  pieceOK_join_map (start := 64710) (mid := 66222) (stop := 69253)
    (f := rowOf) (rs := r10_53) (ss := (r10_54 ++ r10_55))
    (a := (0, 777947)) (b := (0, 256160)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_53 hrows) (combine_10_51 hrows)

private theorem combine_10_53 (hrows : RowsOK) :
    pieceOK 70790 73788 weights (fun i => rawEntry i 10) (rowsOf (r10_57 ++ r10_58)) (0, 255443) 1408 = true :=
  pieceOK_join_map (start := 70790) (mid := 72258) (stop := 73788)
    (f := rowOf) (rs := r10_57) (ss := r10_58)
    (a := (0, 1023053)) (b := (0, 817566)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_57 hrows) (p_direct_check_10_58 hrows)

private theorem combine_10_54 (hrows : RowsOK) :
    pieceOK 69253 73788 weights (fun i => rawEntry i 10) (rowsOf (r10_56 ++ (r10_57 ++ r10_58))) (0, 882530) 2112 = true :=
  pieceOK_join_map (start := 69253) (mid := 70790) (stop := 73788)
    (f := rowOf) (rs := r10_56) (ss := (r10_57 ++ r10_58))
    (a := (0, 955057)) (b := (0, 255443)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_56 hrows) (combine_10_53 hrows)

private theorem combine_10_55 (hrows : RowsOK) :
    pieceOK 64710 73788 weights (fun i => rawEntry i 10) (rowsOf ((r10_53 ++ (r10_54 ++ r10_55)) ++ (r10_56 ++ (r10_57 ++ r10_58)))) (0, 344345) 4224 = true :=
  pieceOK_join_map (start := 64710) (mid := 69253) (stop := 73788)
    (f := rowOf) (rs := (r10_53 ++ (r10_54 ++ r10_55))) (ss := (r10_56 ++ (r10_57 ++ r10_58)))
    (a := (0, 538235)) (b := (0, 882530)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_52 hrows) (combine_10_54 hrows)

private theorem combine_10_56 (hrows : RowsOK) :
    pieceOK 56023 73788 weights (fun i => rawEntry i 10) (rowsOf (((r10_47 ++ (r10_48 ++ r10_49)) ++ (r10_50 ++ (r10_51 ++ r10_52))) ++ ((r10_53 ++ (r10_54 ++ r10_55)) ++ (r10_56 ++ (r10_57 ++ r10_58))))) (0, 317048) 8448 = true :=
  pieceOK_join_map (start := 56023) (mid := 64710) (stop := 73788)
    (f := rowOf) (rs := ((r10_47 ++ (r10_48 ++ r10_49)) ++ (r10_50 ++ (r10_51 ++ r10_52)))) (ss := ((r10_53 ++ (r10_54 ++ r10_55)) ++ (r10_56 ++ (r10_57 ++ r10_58))))
    (a := (0, 104289)) (b := (0, 344345)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_10_50 hrows) (combine_10_55 hrows)

private theorem combine_10_57 (hrows : RowsOK) :
    pieceOK 75352 78355 weights (fun i => rawEntry i 10) (rowsOf (r10_60 ++ r10_61)) (0, 103863) 1408 = true :=
  pieceOK_join_map (start := 75352) (mid := 76848) (stop := 78355)
    (f := rowOf) (rs := r10_60) (ss := r10_61)
    (a := (0, 10913)) (b := (0, 114454)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_60 hrows) (p_direct_check_10_61 hrows)

private theorem combine_10_58 (hrows : RowsOK) :
    pieceOK 73788 78355 weights (fun i => rawEntry i 10) (rowsOf (r10_59 ++ (r10_60 ++ r10_61))) (0, 653647) 2112 = true :=
  pieceOK_join_map (start := 73788) (mid := 75352) (stop := 78355)
    (f := rowOf) (rs := r10_59) (ss := (r10_60 ++ r10_61))
    (a := (0, 552184)) (b := (0, 103863)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_59 hrows) (combine_10_57 hrows)

private theorem combine_10_59 (hrows : RowsOK) :
    pieceOK 79931 83067 weights (fun i => rawEntry i 10) (rowsOf (r10_63 ++ r10_64)) (0, 215916) 1408 = true :=
  pieceOK_join_map (start := 79931) (mid := 81429) (stop := 83067)
    (f := rowOf) (rs := r10_63) (ss := r10_64)
    (a := (0, 170663)) (b := (0, 119243)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_63 hrows) (p_direct_check_10_64 hrows)

private theorem combine_10_60 (hrows : RowsOK) :
    pieceOK 78355 83067 weights (fun i => rawEntry i 10) (rowsOf (r10_62 ++ (r10_63 ++ r10_64))) (0, 651573) 2112 = true :=
  pieceOK_join_map (start := 78355) (mid := 79931) (stop := 83067)
    (f := rowOf) (rs := r10_62) (ss := (r10_63 ++ r10_64))
    (a := (0, 703065)) (b := (0, 215916)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_62 hrows) (combine_10_59 hrows)

private theorem combine_10_61 (hrows : RowsOK) :
    pieceOK 73788 83067 weights (fun i => rawEntry i 10) (rowsOf ((r10_59 ++ (r10_60 ++ r10_61)) ++ (r10_62 ++ (r10_63 ++ r10_64)))) (0, 2170) 4224 = true :=
  pieceOK_join_map (start := 73788) (mid := 78355) (stop := 83067)
    (f := rowOf) (rs := (r10_59 ++ (r10_60 ++ r10_61))) (ss := (r10_62 ++ (r10_63 ++ r10_64)))
    (a := (0, 653647)) (b := (0, 651573)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_58 hrows) (combine_10_60 hrows)

private theorem combine_10_62 (hrows : RowsOK) :
    pieceOK 84622 87845 weights (fun i => rawEntry i 10) (rowsOf (r10_66 ++ r10_67)) (0, 802708) 1408 = true :=
  pieceOK_join_map (start := 84622) (mid := 86249) (stop := 87845)
    (f := rowOf) (rs := r10_66) (ss := r10_67)
    (a := (0, 1020133)) (b := (0, 241521)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_66 hrows) (p_direct_check_10_67 hrows)

private theorem combine_10_63 (hrows : RowsOK) :
    pieceOK 83067 87845 weights (fun i => rawEntry i 10) (rowsOf (r10_65 ++ (r10_66 ++ r10_67))) (0, 854136) 2112 = true :=
  pieceOK_join_map (start := 83067) (mid := 84622) (stop := 87845)
    (f := rowOf) (rs := r10_65) (ss := (r10_66 ++ r10_67))
    (a := (0, 79852)) (b := (0, 802708)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_65 hrows) (combine_10_62 hrows)

private theorem combine_10_64 (hrows : RowsOK) :
    pieceOK 89386 92650 weights (fun i => rawEntry i 10) (rowsOf (r10_69 ++ r10_70)) (0, 102679) 1408 = true :=
  pieceOK_join_map (start := 89386) (mid := 90999) (stop := 92650)
    (f := rowOf) (rs := r10_69) (ss := r10_70)
    (a := (0, 528527)) (b := (0, 623000)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_69 hrows) (p_direct_check_10_70 hrows)

private theorem combine_10_65 (hrows : RowsOK) :
    pieceOK 87845 92650 weights (fun i => rawEntry i 10) (rowsOf (r10_68 ++ (r10_69 ++ r10_70))) (0, 630940) 2112 = true :=
  pieceOK_join_map (start := 87845) (mid := 89386) (stop := 92650)
    (f := rowOf) (rs := r10_68) (ss := (r10_69 ++ r10_70))
    (a := (0, 536971)) (b := (0, 102679)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_68 hrows) (combine_10_64 hrows)

private theorem combine_10_66 (hrows : RowsOK) :
    pieceOK 83067 92650 weights (fun i => rawEntry i 10) (rowsOf ((r10_65 ++ (r10_66 ++ r10_67)) ++ (r10_68 ++ (r10_69 ++ r10_70)))) (0, 305380) 4224 = true :=
  pieceOK_join_map (start := 83067) (mid := 87845) (stop := 92650)
    (f := rowOf) (rs := (r10_65 ++ (r10_66 ++ r10_67))) (ss := (r10_68 ++ (r10_69 ++ r10_70)))
    (a := (0, 854136)) (b := (0, 630940)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_63 hrows) (combine_10_65 hrows)

private theorem combine_10_67 (hrows : RowsOK) :
    pieceOK 73788 92650 weights (fun i => rawEntry i 10) (rowsOf (((r10_59 ++ (r10_60 ++ r10_61)) ++ (r10_62 ++ (r10_63 ++ r10_64))) ++ ((r10_65 ++ (r10_66 ++ r10_67)) ++ (r10_68 ++ (r10_69 ++ r10_70))))) (0, 303262) 8448 = true :=
  pieceOK_join_map (start := 73788) (mid := 83067) (stop := 92650)
    (f := rowOf) (rs := ((r10_59 ++ (r10_60 ++ r10_61)) ++ (r10_62 ++ (r10_63 ++ r10_64)))) (ss := ((r10_65 ++ (r10_66 ++ r10_67)) ++ (r10_68 ++ (r10_69 ++ r10_70))))
    (a := (0, 2170)) (b := (0, 305380)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_10_61 hrows) (combine_10_66 hrows)

private theorem combine_10_68 (hrows : RowsOK) :
    pieceOK 56023 92650 weights (fun i => rawEntry i 10) (rowsOf ((((r10_47 ++ (r10_48 ++ r10_49)) ++ (r10_50 ++ (r10_51 ++ r10_52))) ++ ((r10_53 ++ (r10_54 ++ r10_55)) ++ (r10_56 ++ (r10_57 ++ r10_58)))) ++ (((r10_59 ++ (r10_60 ++ r10_61)) ++ (r10_62 ++ (r10_63 ++ r10_64))) ++ ((r10_65 ++ (r10_66 ++ r10_67)) ++ (r10_68 ++ (r10_69 ++ r10_70)))))) (0, 30438) 16896 = true :=
  pieceOK_join_map (start := 56023) (mid := 73788) (stop := 92650)
    (f := rowOf) (rs := (((r10_47 ++ (r10_48 ++ r10_49)) ++ (r10_50 ++ (r10_51 ++ r10_52))) ++ ((r10_53 ++ (r10_54 ++ r10_55)) ++ (r10_56 ++ (r10_57 ++ r10_58))))) (ss := (((r10_59 ++ (r10_60 ++ r10_61)) ++ (r10_62 ++ (r10_63 ++ r10_64))) ++ ((r10_65 ++ (r10_66 ++ r10_67)) ++ (r10_68 ++ (r10_69 ++ r10_70)))))
    (a := (0, 317048)) (b := (0, 303262)) (k := 8448) (l := 8448)
    (by decide) (by decide) (combine_10_56 hrows) (combine_10_67 hrows)

private theorem combine_10_69 (hrows : RowsOK) :
    pieceOK 94240 97610 weights (fun i => rawEntry i 10) (rowsOf (r10_72 ++ r10_73)) (0, 74579) 1408 = true :=
  pieceOK_join_map (start := 94240) (mid := 95893) (stop := 97610)
    (f := rowOf) (rs := r10_72) (ss := r10_73)
    (a := (0, 497237)) (b := (0, 439558)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_72 hrows) (p_direct_check_10_73 hrows)

private theorem combine_10_70 (hrows : RowsOK) :
    pieceOK 92650 97610 weights (fun i => rawEntry i 10) (rowsOf (r10_71 ++ (r10_72 ++ r10_73))) (0, 403181) 2112 = true :=
  pieceOK_join_map (start := 92650) (mid := 94240) (stop := 97610)
    (f := rowOf) (rs := r10_71) (ss := (r10_72 ++ r10_73))
    (a := (0, 460222)) (b := (0, 74579)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_71 hrows) (combine_10_69 hrows)

private theorem combine_10_71 (hrows : RowsOK) :
    pieceOK 99273 102682 weights (fun i => rawEntry i 10) (rowsOf (r10_75 ++ r10_76)) (0, 336655) 1408 = true :=
  pieceOK_join_map (start := 99273) (mid := 101002) (stop := 102682)
    (f := rowOf) (rs := r10_75) (ss := r10_76)
    (a := (0, 966087)) (b := (0, 761544)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_75 hrows) (p_direct_check_10_76 hrows)

private theorem combine_10_72 (hrows : RowsOK) :
    pieceOK 97610 102682 weights (fun i => rawEntry i 10) (rowsOf (r10_74 ++ (r10_75 ++ r10_76))) (0, 726825) 2112 = true :=
  pieceOK_join_map (start := 97610) (mid := 99273) (stop := 102682)
    (f := rowOf) (rs := r10_74) (ss := (r10_75 ++ r10_76))
    (a := (0, 930854)) (b := (0, 336655)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_74 hrows) (combine_10_71 hrows)

private theorem combine_10_73 (hrows : RowsOK) :
    pieceOK 92650 102682 weights (fun i => rawEntry i 10) (rowsOf ((r10_71 ++ (r10_72 ++ r10_73)) ++ (r10_74 ++ (r10_75 ++ r10_76)))) (0, 864708) 4224 = true :=
  pieceOK_join_map (start := 92650) (mid := 97610) (stop := 102682)
    (f := rowOf) (rs := (r10_71 ++ (r10_72 ++ r10_73))) (ss := (r10_74 ++ (r10_75 ++ r10_76)))
    (a := (0, 403181)) (b := (0, 726825)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_70 hrows) (combine_10_72 hrows)

private theorem combine_10_74 (hrows : RowsOK) :
    pieceOK 104395 107889 weights (fun i => rawEntry i 10) (rowsOf (r10_78 ++ r10_79)) (0, 804549) 1408 = true :=
  pieceOK_join_map (start := 104395) (mid := 106127) (stop := 107889)
    (f := rowOf) (rs := r10_78) (ss := r10_79)
    (a := (0, 361505)) (b := (0, 639716)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_78 hrows) (p_direct_check_10_79 hrows)

private theorem combine_10_75 (hrows : RowsOK) :
    pieceOK 102682 107889 weights (fun i => rawEntry i 10) (rowsOf (r10_77 ++ (r10_78 ++ r10_79))) (0, 471506) 2112 = true :=
  pieceOK_join_map (start := 102682) (mid := 104395) (stop := 107889)
    (f := rowOf) (rs := r10_77) (ss := (r10_78 ++ r10_79))
    (a := (0, 751383)) (b := (0, 804549)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_77 hrows) (combine_10_74 hrows)

private theorem combine_10_76 (hrows : RowsOK) :
    pieceOK 109673 113108 weights (fun i => rawEntry i 10) (rowsOf (r10_81 ++ r10_82)) (0, 1030576) 1408 = true :=
  pieceOK_join_map (start := 109673) (mid := 111339) (stop := 113108)
    (f := rowOf) (rs := r10_81) (ss := r10_82)
    (a := (0, 745050)) (b := (0, 321514)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_81 hrows) (p_direct_check_10_82 hrows)

private theorem combine_10_77 (hrows : RowsOK) :
    pieceOK 107889 113108 weights (fun i => rawEntry i 10) (rowsOf (r10_80 ++ (r10_81 ++ r10_82))) (0, 147707) 2112 = true :=
  pieceOK_join_map (start := 107889) (mid := 109673) (stop := 113108)
    (f := rowOf) (rs := r10_80) (ss := (r10_81 ++ r10_82))
    (a := (0, 915787)) (b := (0, 1030576)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_80 hrows) (combine_10_76 hrows)

private theorem combine_10_78 (hrows : RowsOK) :
    pieceOK 102682 113108 weights (fun i => rawEntry i 10) (rowsOf ((r10_77 ++ (r10_78 ++ r10_79)) ++ (r10_80 ++ (r10_81 ++ r10_82)))) (0, 356649) 4224 = true :=
  pieceOK_join_map (start := 102682) (mid := 107889) (stop := 113108)
    (f := rowOf) (rs := (r10_77 ++ (r10_78 ++ r10_79))) (ss := (r10_80 ++ (r10_81 ++ r10_82)))
    (a := (0, 471506)) (b := (0, 147707)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_75 hrows) (combine_10_77 hrows)

private theorem combine_10_79 (hrows : RowsOK) :
    pieceOK 92650 113108 weights (fun i => rawEntry i 10) (rowsOf (((r10_71 ++ (r10_72 ++ r10_73)) ++ (r10_74 ++ (r10_75 ++ r10_76))) ++ ((r10_77 ++ (r10_78 ++ r10_79)) ++ (r10_80 ++ (r10_81 ++ r10_82))))) (0, 540909) 8448 = true :=
  pieceOK_join_map (start := 92650) (mid := 102682) (stop := 113108)
    (f := rowOf) (rs := ((r10_71 ++ (r10_72 ++ r10_73)) ++ (r10_74 ++ (r10_75 ++ r10_76)))) (ss := ((r10_77 ++ (r10_78 ++ r10_79)) ++ (r10_80 ++ (r10_81 ++ r10_82))))
    (a := (0, 864708)) (b := (0, 356649)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_10_73 hrows) (combine_10_78 hrows)

private theorem combine_10_80 (hrows : RowsOK) :
    pieceOK 114818 118445 weights (fun i => rawEntry i 10) (rowsOf (r10_84 ++ r10_85)) (0, 163349) 1408 = true :=
  pieceOK_join_map (start := 114818) (mid := 116590) (stop := 118445)
    (f := rowOf) (rs := r10_84) (ss := r10_85)
    (a := (0, 932737)) (b := (0, 804244)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_84 hrows) (p_direct_check_10_85 hrows)

private theorem combine_10_81 (hrows : RowsOK) :
    pieceOK 113108 118445 weights (fun i => rawEntry i 10) (rowsOf (r10_83 ++ (r10_84 ++ r10_85))) (0, 129385) 2112 = true :=
  pieceOK_join_map (start := 113108) (mid := 114818) (stop := 118445)
    (f := rowOf) (rs := r10_83) (ss := (r10_84 ++ r10_85))
    (a := (0, 231292)) (b := (0, 163349)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_83 hrows) (combine_10_80 hrows)

private theorem combine_10_82 (hrows : RowsOK) :
    pieceOK 120219 123803 weights (fun i => rawEntry i 10) (rowsOf (r10_87 ++ r10_88)) (0, 652006) 1408 = true :=
  pieceOK_join_map (start := 120219) (mid := 121998) (stop := 123803)
    (f := rowOf) (rs := r10_87) (ss := r10_88)
    (a := (0, 659794)) (b := (0, 254900)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_87 hrows) (p_direct_check_10_88 hrows)

private theorem combine_10_83 (hrows : RowsOK) :
    pieceOK 118445 123803 weights (fun i => rawEntry i 10) (rowsOf (r10_86 ++ (r10_87 ++ r10_88))) (0, 1002549) 2112 = true :=
  pieceOK_join_map (start := 118445) (mid := 120219) (stop := 123803)
    (f := rowOf) (rs := r10_86) (ss := (r10_87 ++ r10_88))
    (a := (0, 442067)) (b := (0, 652006)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_86 hrows) (combine_10_82 hrows)

private theorem combine_10_84 (hrows : RowsOK) :
    pieceOK 113108 123803 weights (fun i => rawEntry i 10) (rowsOf ((r10_83 ++ (r10_84 ++ r10_85)) ++ (r10_86 ++ (r10_87 ++ r10_88)))) (0, 963932) 4224 = true :=
  pieceOK_join_map (start := 113108) (mid := 118445) (stop := 123803)
    (f := rowOf) (rs := (r10_83 ++ (r10_84 ++ r10_85))) (ss := (r10_86 ++ (r10_87 ++ r10_88)))
    (a := (0, 129385)) (b := (0, 1002549)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_10_81 hrows) (combine_10_83 hrows)

private theorem combine_10_85 (hrows : RowsOK) :
    pieceOK 125718 129368 weights (fun i => rawEntry i 10) (rowsOf (r10_90 ++ r10_91)) (0, 702706) 1408 = true :=
  pieceOK_join_map (start := 125718) (mid := 127556) (stop := 129368)
    (f := rowOf) (rs := r10_90) (ss := r10_91)
    (a := (0, 674422)) (b := (0, 62084)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_10_90 hrows) (p_direct_check_10_91 hrows)

private theorem combine_10_86 (hrows : RowsOK) :
    pieceOK 123803 129368 weights (fun i => rawEntry i 10) (rowsOf (r10_89 ++ (r10_90 ++ r10_91))) (0, 414131) 2112 = true :=
  pieceOK_join_map (start := 123803) (mid := 125718) (stop := 129368)
    (f := rowOf) (rs := r10_89) (ss := (r10_90 ++ r10_91))
    (a := (0, 846145)) (b := (0, 702706)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_10_89 hrows) (combine_10_85 hrows)

private theorem combine_10_87 (hrows : RowsOK) :
    pieceOK 131307 149155 weights (fun i => rawEntry i 10) (rowsOf (r10_93 ++ r10_94)) (0, 390407) 896 = true :=
  pieceOK_join_map (start := 131307) (mid := 133171) (stop := 149155)
    (f := rowOf) (rs := r10_93) (ss := r10_94)
    (a := (0, 697597)) (b := (0, 1004026)) (k := 704) (l := 192)
    (by decide) (by decide) (p_direct_check_10_93 hrows) (p_direct_check_10_94 hrows)

private theorem combine_10_88 (hrows : RowsOK) :
    pieceOK 129368 149155 weights (fun i => rawEntry i 10) (rowsOf (r10_92 ++ (r10_93 ++ r10_94))) (0, 166326) 1600 = true :=
  pieceOK_join_map (start := 129368) (mid := 131307) (stop := 149155)
    (f := rowOf) (rs := r10_92) (ss := (r10_93 ++ r10_94))
    (a := (0, 490673)) (b := (0, 390407)) (k := 704) (l := 896)
    (by decide) (by decide) (p_direct_check_10_92 hrows) (combine_10_87 hrows)

private theorem combine_10_89 (hrows : RowsOK) :
    pieceOK 123803 149155 weights (fun i => rawEntry i 10) (rowsOf ((r10_89 ++ (r10_90 ++ r10_91)) ++ (r10_92 ++ (r10_93 ++ r10_94)))) (0, 317445) 3712 = true :=
  pieceOK_join_map (start := 123803) (mid := 129368) (stop := 149155)
    (f := rowOf) (rs := (r10_89 ++ (r10_90 ++ r10_91))) (ss := (r10_92 ++ (r10_93 ++ r10_94)))
    (a := (0, 414131)) (b := (0, 166326)) (k := 2112) (l := 1600)
    (by decide) (by decide) (combine_10_86 hrows) (combine_10_88 hrows)

private theorem combine_10_90 (hrows : RowsOK) :
    pieceOK 113108 149155 weights (fun i => rawEntry i 10) (rowsOf (((r10_83 ++ (r10_84 ++ r10_85)) ++ (r10_86 ++ (r10_87 ++ r10_88))) ++ ((r10_89 ++ (r10_90 ++ r10_91)) ++ (r10_92 ++ (r10_93 ++ r10_94))))) (0, 683353) 7936 = true :=
  pieceOK_join_map (start := 113108) (mid := 123803) (stop := 149155)
    (f := rowOf) (rs := ((r10_83 ++ (r10_84 ++ r10_85)) ++ (r10_86 ++ (r10_87 ++ r10_88)))) (ss := ((r10_89 ++ (r10_90 ++ r10_91)) ++ (r10_92 ++ (r10_93 ++ r10_94))))
    (a := (0, 963932)) (b := (0, 317445)) (k := 4224) (l := 3712)
    (by decide) (by decide) (combine_10_84 hrows) (combine_10_89 hrows)

private theorem combine_10_91 (hrows : RowsOK) :
    pieceOK 92650 149155 weights (fun i => rawEntry i 10) (rowsOf ((((r10_71 ++ (r10_72 ++ r10_73)) ++ (r10_74 ++ (r10_75 ++ r10_76))) ++ ((r10_77 ++ (r10_78 ++ r10_79)) ++ (r10_80 ++ (r10_81 ++ r10_82)))) ++ (((r10_83 ++ (r10_84 ++ r10_85)) ++ (r10_86 ++ (r10_87 ++ r10_88))) ++ ((r10_89 ++ (r10_90 ++ r10_91)) ++ (r10_92 ++ (r10_93 ++ r10_94)))))) (0, 142772) 16384 = true :=
  pieceOK_join_map (start := 92650) (mid := 113108) (stop := 149155)
    (f := rowOf) (rs := (((r10_71 ++ (r10_72 ++ r10_73)) ++ (r10_74 ++ (r10_75 ++ r10_76))) ++ ((r10_77 ++ (r10_78 ++ r10_79)) ++ (r10_80 ++ (r10_81 ++ r10_82))))) (ss := (((r10_83 ++ (r10_84 ++ r10_85)) ++ (r10_86 ++ (r10_87 ++ r10_88))) ++ ((r10_89 ++ (r10_90 ++ r10_91)) ++ (r10_92 ++ (r10_93 ++ r10_94)))))
    (a := (0, 540909)) (b := (0, 683353)) (k := 8448) (l := 7936)
    (by decide) (by decide) (combine_10_79 hrows) (combine_10_90 hrows)

private theorem combine_10_92 (hrows : RowsOK) :
    pieceOK 56023 149155 weights (fun i => rawEntry i 10) (rowsOf (((((r10_47 ++ (r10_48 ++ r10_49)) ++ (r10_50 ++ (r10_51 ++ r10_52))) ++ ((r10_53 ++ (r10_54 ++ r10_55)) ++ (r10_56 ++ (r10_57 ++ r10_58)))) ++ (((r10_59 ++ (r10_60 ++ r10_61)) ++ (r10_62 ++ (r10_63 ++ r10_64))) ++ ((r10_65 ++ (r10_66 ++ r10_67)) ++ (r10_68 ++ (r10_69 ++ r10_70))))) ++ ((((r10_71 ++ (r10_72 ++ r10_73)) ++ (r10_74 ++ (r10_75 ++ r10_76))) ++ ((r10_77 ++ (r10_78 ++ r10_79)) ++ (r10_80 ++ (r10_81 ++ r10_82)))) ++ (((r10_83 ++ (r10_84 ++ r10_85)) ++ (r10_86 ++ (r10_87 ++ r10_88))) ++ ((r10_89 ++ (r10_90 ++ r10_91)) ++ (r10_92 ++ (r10_93 ++ r10_94))))))) (0, 154450) 33280 = true :=
  pieceOK_join_map (start := 56023) (mid := 92650) (stop := 149155)
    (f := rowOf) (rs := ((((r10_47 ++ (r10_48 ++ r10_49)) ++ (r10_50 ++ (r10_51 ++ r10_52))) ++ ((r10_53 ++ (r10_54 ++ r10_55)) ++ (r10_56 ++ (r10_57 ++ r10_58)))) ++ (((r10_59 ++ (r10_60 ++ r10_61)) ++ (r10_62 ++ (r10_63 ++ r10_64))) ++ ((r10_65 ++ (r10_66 ++ r10_67)) ++ (r10_68 ++ (r10_69 ++ r10_70)))))) (ss := ((((r10_71 ++ (r10_72 ++ r10_73)) ++ (r10_74 ++ (r10_75 ++ r10_76))) ++ ((r10_77 ++ (r10_78 ++ r10_79)) ++ (r10_80 ++ (r10_81 ++ r10_82)))) ++ (((r10_83 ++ (r10_84 ++ r10_85)) ++ (r10_86 ++ (r10_87 ++ r10_88))) ++ ((r10_89 ++ (r10_90 ++ r10_91)) ++ (r10_92 ++ (r10_93 ++ r10_94))))))
    (a := (0, 30438)) (b := (0, 142772)) (k := 16896) (l := 16384)
    (by decide) (by decide) (combine_10_68 hrows) (combine_10_91 hrows)

private theorem combine_10_93 (hrows : RowsOK) :
    pieceOK 0 149155 weights (fun i => rawEntry i 10) (rowsOf ((((((r10_0 ++ r10_1) ++ (r10_2 ++ (r10_3 ++ r10_4))) ++ ((r10_5 ++ (r10_6 ++ r10_7)) ++ (r10_8 ++ (r10_9 ++ r10_10)))) ++ (((r10_11 ++ (r10_12 ++ r10_13)) ++ (r10_14 ++ (r10_15 ++ r10_16))) ++ ((r10_17 ++ (r10_18 ++ r10_19)) ++ (r10_20 ++ (r10_21 ++ r10_22))))) ++ ((((r10_23 ++ (r10_24 ++ r10_25)) ++ (r10_26 ++ (r10_27 ++ r10_28))) ++ ((r10_29 ++ (r10_30 ++ r10_31)) ++ (r10_32 ++ (r10_33 ++ r10_34)))) ++ (((r10_35 ++ (r10_36 ++ r10_37)) ++ (r10_38 ++ (r10_39 ++ r10_40))) ++ ((r10_41 ++ (r10_42 ++ r10_43)) ++ (r10_44 ++ (r10_45 ++ r10_46)))))) ++ (((((r10_47 ++ (r10_48 ++ r10_49)) ++ (r10_50 ++ (r10_51 ++ r10_52))) ++ ((r10_53 ++ (r10_54 ++ r10_55)) ++ (r10_56 ++ (r10_57 ++ r10_58)))) ++ (((r10_59 ++ (r10_60 ++ r10_61)) ++ (r10_62 ++ (r10_63 ++ r10_64))) ++ ((r10_65 ++ (r10_66 ++ r10_67)) ++ (r10_68 ++ (r10_69 ++ r10_70))))) ++ ((((r10_71 ++ (r10_72 ++ r10_73)) ++ (r10_74 ++ (r10_75 ++ r10_76))) ++ ((r10_77 ++ (r10_78 ++ r10_79)) ++ (r10_80 ++ (r10_81 ++ r10_82)))) ++ (((r10_83 ++ (r10_84 ++ r10_85)) ++ (r10_86 ++ (r10_87 ++ r10_88))) ++ ((r10_89 ++ (r10_90 ++ r10_91)) ++ (r10_92 ++ (r10_93 ++ r10_94)))))))) (0, 0) 66368 = true :=
  pieceOK_join_map (start := 0) (mid := 56023) (stop := 149155)
    (f := rowOf) (rs := (((((r10_0 ++ r10_1) ++ (r10_2 ++ (r10_3 ++ r10_4))) ++ ((r10_5 ++ (r10_6 ++ r10_7)) ++ (r10_8 ++ (r10_9 ++ r10_10)))) ++ (((r10_11 ++ (r10_12 ++ r10_13)) ++ (r10_14 ++ (r10_15 ++ r10_16))) ++ ((r10_17 ++ (r10_18 ++ r10_19)) ++ (r10_20 ++ (r10_21 ++ r10_22))))) ++ ((((r10_23 ++ (r10_24 ++ r10_25)) ++ (r10_26 ++ (r10_27 ++ r10_28))) ++ ((r10_29 ++ (r10_30 ++ r10_31)) ++ (r10_32 ++ (r10_33 ++ r10_34)))) ++ (((r10_35 ++ (r10_36 ++ r10_37)) ++ (r10_38 ++ (r10_39 ++ r10_40))) ++ ((r10_41 ++ (r10_42 ++ r10_43)) ++ (r10_44 ++ (r10_45 ++ r10_46))))))) (ss := (((((r10_47 ++ (r10_48 ++ r10_49)) ++ (r10_50 ++ (r10_51 ++ r10_52))) ++ ((r10_53 ++ (r10_54 ++ r10_55)) ++ (r10_56 ++ (r10_57 ++ r10_58)))) ++ (((r10_59 ++ (r10_60 ++ r10_61)) ++ (r10_62 ++ (r10_63 ++ r10_64))) ++ ((r10_65 ++ (r10_66 ++ r10_67)) ++ (r10_68 ++ (r10_69 ++ r10_70))))) ++ ((((r10_71 ++ (r10_72 ++ r10_73)) ++ (r10_74 ++ (r10_75 ++ r10_76))) ++ ((r10_77 ++ (r10_78 ++ r10_79)) ++ (r10_80 ++ (r10_81 ++ r10_82)))) ++ (((r10_83 ++ (r10_84 ++ r10_85)) ++ (r10_86 ++ (r10_87 ++ r10_88))) ++ ((r10_89 ++ (r10_90 ++ r10_91)) ++ (r10_92 ++ (r10_93 ++ r10_94)))))))
    (a := (0, 154450)) (b := (0, 154450)) (k := 33088) (l := 33280)
    (by decide) (by decide) (combine_10_45 hrows) (combine_10_92 hrows)

private theorem C10all_direct (hrows : RowsOK) :
    pieceOK 0 149155 weights (fun i => rawEntry i 10) (column 10) (0, 0) 66368 = true := by
  change pieceOK 0 149155 weights (fun i => rawEntry i 10) (rowsOf heavy10) (0, 0) 66368 = true
  exact combine_10_93 hrows

theorem C10_direct (hrows : RowsOK) : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 10 1 66368 := by
  have h := pieceOK_sound (C10all_direct hrows)
  constructor
  · simp only [FlatLead.scan, Bool.and_true, columnOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, h.2.1.trans (by decide +kernel : (0, 0) = wanted 10)⟩
  · simpa only [sumRange, Nat.add_zero] using h.2.2

theorem allCol010 (hrows : RowsOK) : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 10 1 66368 := (C10_direct hrows)

assert_axioms_only allCol010

end Elkies28.K28FourData
