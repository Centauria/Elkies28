import K28FourData.Columns
import K28FourData.Heavy6_00
import K28FourData.Heavy6_01
import K28FourData.Heavy6_02
import K28FourData.Heavy6_03
import K28FourData.Heavy6_04
import K28FourData.Heavy6_05
import K28FourData.Heavy6_06
import K28FourData.Heavy6_07
import K28FourData.Heavy6_08
import K28FourData.Heavy6_09
import K28FourData.Heavy6_10
import K28FourData.Heavy6_11
import K28Audit.AxiomCheck

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem p_direct_check_6_0 (hrows : RowsOK) :
    pieceOK 0 971 weights (fun i => rawEntry i 6) (rowsOf r6_0) (392339, 564569) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_0

private theorem p_direct_check_6_1 (hrows : RowsOK) :
    pieceOK 971 1936 weights (fun i => rawEntry i 6) (rowsOf r6_1) (952644, 313001) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_1

private theorem p_direct_check_6_2 (hrows : RowsOK) :
    pieceOK 1936 2925 weights (fun i => rawEntry i 6) (rowsOf r6_2) (132866, 829662) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_2

private theorem p_direct_check_6_3 (hrows : RowsOK) :
    pieceOK 2925 3907 weights (fun i => rawEntry i 6) (rowsOf r6_3) (477495, 163501) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_3

private theorem p_direct_check_6_4 (hrows : RowsOK) :
    pieceOK 3907 4929 weights (fun i => rawEntry i 6) (rowsOf r6_4) (200723, 800944) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_4

private theorem p_direct_check_6_5 (hrows : RowsOK) :
    pieceOK 4929 5952 weights (fun i => rawEntry i 6) (rowsOf r6_5) (628165, 601046) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_5

private theorem p_direct_check_6_6 (hrows : RowsOK) :
    pieceOK 5952 7004 weights (fun i => rawEntry i 6) (rowsOf r6_6) (401101, 489544) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_6

private theorem p_direct_check_6_7 (hrows : RowsOK) :
    pieceOK 7004 8017 weights (fun i => rawEntry i 6) (rowsOf r6_7) (503534, 90338) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_7

private theorem p_direct_check_6_8 (hrows : RowsOK) :
    pieceOK 8017 9090 weights (fun i => rawEntry i 6) (rowsOf r6_8) (550410, 754735) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_8

private theorem p_direct_check_6_9 (hrows : RowsOK) :
    pieceOK 9090 10176 weights (fun i => rawEntry i 6) (rowsOf r6_9) (885054, 963724) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_9

private theorem p_direct_check_6_10 (hrows : RowsOK) :
    pieceOK 10176 11261 weights (fun i => rawEntry i 6) (rowsOf r6_10) (676661, 593252) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_10

private theorem p_direct_check_6_11 (hrows : RowsOK) :
    pieceOK 11261 12334 weights (fun i => rawEntry i 6) (rowsOf r6_11) (681393, 1346) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_11

private theorem p_direct_check_6_12 (hrows : RowsOK) :
    pieceOK 12334 13399 weights (fun i => rawEntry i 6) (rowsOf r6_12) (278414, 865241) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_12

private theorem p_direct_check_6_13 (hrows : RowsOK) :
    pieceOK 13399 14464 weights (fun i => rawEntry i 6) (rowsOf r6_13) (492336, 758940) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_13

private theorem p_direct_check_6_14 (hrows : RowsOK) :
    pieceOK 14464 15574 weights (fun i => rawEntry i 6) (rowsOf r6_14) (709370, 536086) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_14

private theorem p_direct_check_6_15 (hrows : RowsOK) :
    pieceOK 15574 16698 weights (fun i => rawEntry i 6) (rowsOf r6_15) (302553, 80923) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_15

private theorem p_direct_check_6_16 (hrows : RowsOK) :
    pieceOK 16698 17843 weights (fun i => rawEntry i 6) (rowsOf r6_16) (648718, 414039) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_16

private theorem p_direct_check_6_17 (hrows : RowsOK) :
    pieceOK 17843 18990 weights (fun i => rawEntry i 6) (rowsOf r6_17) (96506, 1010806) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_17

private theorem p_direct_check_6_18 (hrows : RowsOK) :
    pieceOK 18990 20166 weights (fun i => rawEntry i 6) (rowsOf r6_18) (791785, 423405) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_18

private theorem p_direct_check_6_19 (hrows : RowsOK) :
    pieceOK 20166 21312 weights (fun i => rawEntry i 6) (rowsOf r6_19) (452704, 1038212) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_19

private theorem p_direct_check_6_20 (hrows : RowsOK) :
    pieceOK 21312 22508 weights (fun i => rawEntry i 6) (rowsOf r6_20) (1017871, 1033067) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_20

private theorem p_direct_check_6_21 (hrows : RowsOK) :
    pieceOK 22508 23689 weights (fun i => rawEntry i 6) (rowsOf r6_21) (979213, 905446) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_21

private theorem p_direct_check_6_22 (hrows : RowsOK) :
    pieceOK 23689 24877 weights (fun i => rawEntry i 6) (rowsOf r6_22) (892045, 955284) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_22

private theorem p_direct_check_6_23 (hrows : RowsOK) :
    pieceOK 24877 26039 weights (fun i => rawEntry i 6) (rowsOf r6_23) (59373, 457976) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_23

private theorem p_direct_check_6_24 (hrows : RowsOK) :
    pieceOK 26039 27228 weights (fun i => rawEntry i 6) (rowsOf r6_24) (726276, 653465) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_24

private theorem p_direct_check_6_25 (hrows : RowsOK) :
    pieceOK 27228 28458 weights (fun i => rawEntry i 6) (rowsOf r6_25) (980458, 547204) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_25

private theorem p_direct_check_6_26 (hrows : RowsOK) :
    pieceOK 28458 29637 weights (fun i => rawEntry i 6) (rowsOf r6_26) (633476, 587725) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_26

private theorem p_direct_check_6_27 (hrows : RowsOK) :
    pieceOK 29637 30894 weights (fun i => rawEntry i 6) (rowsOf r6_27) (19412, 578164) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_27

private theorem p_direct_check_6_28 (hrows : RowsOK) :
    pieceOK 30894 32174 weights (fun i => rawEntry i 6) (rowsOf r6_28) (338895, 962001) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_28

private theorem p_direct_check_6_29 (hrows : RowsOK) :
    pieceOK 32174 33471 weights (fun i => rawEntry i 6) (rowsOf r6_29) (530791, 131119) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_29

private theorem p_direct_check_6_30 (hrows : RowsOK) :
    pieceOK 33471 34707 weights (fun i => rawEntry i 6) (rowsOf r6_30) (205528, 792454) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_30

private theorem p_direct_check_6_31 (hrows : RowsOK) :
    pieceOK 34707 35993 weights (fun i => rawEntry i 6) (rowsOf r6_31) (315616, 813570) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_31

private theorem p_direct_check_6_32 (hrows : RowsOK) :
    pieceOK 35993 37243 weights (fun i => rawEntry i 6) (rowsOf r6_32) (605251, 719424) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_32

private theorem p_direct_check_6_33 (hrows : RowsOK) :
    pieceOK 37243 38511 weights (fun i => rawEntry i 6) (rowsOf r6_33) (349403, 1042878) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_33

private theorem p_direct_check_6_34 (hrows : RowsOK) :
    pieceOK 38511 39811 weights (fun i => rawEntry i 6) (rowsOf r6_34) (912255, 62328) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_34

private theorem p_direct_check_6_35 (hrows : RowsOK) :
    pieceOK 39811 41168 weights (fun i => rawEntry i 6) (rowsOf r6_35) (602263, 727528) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_35

private theorem p_direct_check_6_36 (hrows : RowsOK) :
    pieceOK 41168 42427 weights (fun i => rawEntry i 6) (rowsOf r6_36) (802795, 742618) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_36

private theorem p_direct_check_6_37 (hrows : RowsOK) :
    pieceOK 42427 43709 weights (fun i => rawEntry i 6) (rowsOf r6_37) (965730, 640102) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_37

private theorem p_direct_check_6_38 (hrows : RowsOK) :
    pieceOK 43709 45097 weights (fun i => rawEntry i 6) (rowsOf r6_38) (546715, 1013818) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_38

private theorem p_direct_check_6_39 (hrows : RowsOK) :
    pieceOK 45097 46431 weights (fun i => rawEntry i 6) (rowsOf r6_39) (145516, 862715) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_39

private theorem p_direct_check_6_40 (hrows : RowsOK) :
    pieceOK 46431 47790 weights (fun i => rawEntry i 6) (rowsOf r6_40) (423483, 1012384) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_40

private theorem p_direct_check_6_41 (hrows : RowsOK) :
    pieceOK 47790 49151 weights (fun i => rawEntry i 6) (rowsOf r6_41) (819478, 843021) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_41

private theorem p_direct_check_6_42 (hrows : RowsOK) :
    pieceOK 49151 50495 weights (fun i => rawEntry i 6) (rowsOf r6_42) (934192, 604248) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_42

private theorem p_direct_check_6_43 (hrows : RowsOK) :
    pieceOK 50495 51881 weights (fun i => rawEntry i 6) (rowsOf r6_43) (532500, 470304) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_43

private theorem p_direct_check_6_44 (hrows : RowsOK) :
    pieceOK 51881 53230 weights (fun i => rawEntry i 6) (rowsOf r6_44) (840061, 242036) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_44

private theorem p_direct_check_6_45 (hrows : RowsOK) :
    pieceOK 53230 54659 weights (fun i => rawEntry i 6) (rowsOf r6_45) (183103, 510180) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_45

private theorem p_direct_check_6_46 (hrows : RowsOK) :
    pieceOK 54659 56023 weights (fun i => rawEntry i 6) (rowsOf r6_46) (548941, 121235) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_46

private theorem p_direct_check_6_47 (hrows : RowsOK) :
    pieceOK 56023 57473 weights (fun i => rawEntry i 6) (rowsOf r6_47) (295416, 363797) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_47

private theorem p_direct_check_6_48 (hrows : RowsOK) :
    pieceOK 57473 58920 weights (fun i => rawEntry i 6) (rowsOf r6_48) (628149, 227813) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_48

private theorem p_direct_check_6_49 (hrows : RowsOK) :
    pieceOK 58920 60350 weights (fun i => rawEntry i 6) (rowsOf r6_49) (131716, 1035744) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_49

private theorem p_direct_check_6_50 (hrows : RowsOK) :
    pieceOK 60350 61779 weights (fun i => rawEntry i 6) (rowsOf r6_50) (1043313, 163163) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_50

private theorem p_direct_check_6_51 (hrows : RowsOK) :
    pieceOK 61779 63248 weights (fun i => rawEntry i 6) (rowsOf r6_51) (659897, 814662) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_51

private theorem p_direct_check_6_52 (hrows : RowsOK) :
    pieceOK 63248 64710 weights (fun i => rawEntry i 6) (rowsOf r6_52) (135069, 508764) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_52

private theorem p_direct_check_6_53 (hrows : RowsOK) :
    pieceOK 64710 66222 weights (fun i => rawEntry i 6) (rowsOf r6_53) (191206, 808057) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_53

private theorem p_direct_check_6_54 (hrows : RowsOK) :
    pieceOK 66222 67690 weights (fun i => rawEntry i 6) (rowsOf r6_54) (424984, 459022) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_54

private theorem p_direct_check_6_55 (hrows : RowsOK) :
    pieceOK 67690 69253 weights (fun i => rawEntry i 6) (rowsOf r6_55) (750948, 721487) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_55

private theorem p_direct_check_6_56 (hrows : RowsOK) :
    pieceOK 69253 70790 weights (fun i => rawEntry i 6) (rowsOf r6_56) (35928, 402148) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_56

private theorem p_direct_check_6_57 (hrows : RowsOK) :
    pieceOK 70790 72258 weights (fun i => rawEntry i 6) (rowsOf r6_57) (814129, 162744) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_57

private theorem p_direct_check_6_58 (hrows : RowsOK) :
    pieceOK 72258 73788 weights (fun i => rawEntry i 6) (rowsOf r6_58) (805649, 288797) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_58

private theorem p_direct_check_6_59 (hrows : RowsOK) :
    pieceOK 73788 75352 weights (fun i => rawEntry i 6) (rowsOf r6_59) (147720, 589547) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_59

private theorem p_direct_check_6_60 (hrows : RowsOK) :
    pieceOK 75352 76848 weights (fun i => rawEntry i 6) (rowsOf r6_60) (363455, 341534) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_60

private theorem p_direct_check_6_61 (hrows : RowsOK) :
    pieceOK 76848 78355 weights (fun i => rawEntry i 6) (rowsOf r6_61) (606020, 773921) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_61

private theorem p_direct_check_6_62 (hrows : RowsOK) :
    pieceOK 78355 79931 weights (fun i => rawEntry i 6) (rowsOf r6_62) (785488, 1017024) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_62

private theorem p_direct_check_6_63 (hrows : RowsOK) :
    pieceOK 79931 81429 weights (fun i => rawEntry i 6) (rowsOf r6_63) (828774, 22458) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_63

private theorem p_direct_check_6_64 (hrows : RowsOK) :
    pieceOK 81429 83067 weights (fun i => rawEntry i 6) (rowsOf r6_64) (413542, 353152) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_64

private theorem p_direct_check_6_65 (hrows : RowsOK) :
    pieceOK 83067 84622 weights (fun i => rawEntry i 6) (rowsOf r6_65) (175595, 99359) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_65

private theorem p_direct_check_6_66 (hrows : RowsOK) :
    pieceOK 84622 86249 weights (fun i => rawEntry i 6) (rowsOf r6_66) (747873, 809183) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_66

private theorem p_direct_check_6_67 (hrows : RowsOK) :
    pieceOK 86249 87845 weights (fun i => rawEntry i 6) (rowsOf r6_67) (624608, 235875) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_67

private theorem p_direct_check_6_68 (hrows : RowsOK) :
    pieceOK 87845 89386 weights (fun i => rawEntry i 6) (rowsOf r6_68) (593471, 960153) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_68

private theorem p_direct_check_6_69 (hrows : RowsOK) :
    pieceOK 89386 90999 weights (fun i => rawEntry i 6) (rowsOf r6_69) (152891, 983499) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_69

private theorem p_direct_check_6_70 (hrows : RowsOK) :
    pieceOK 90999 92650 weights (fun i => rawEntry i 6) (rowsOf r6_70) (934210, 526858) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_70

private theorem p_direct_check_6_71 (hrows : RowsOK) :
    pieceOK 92650 94240 weights (fun i => rawEntry i 6) (rowsOf r6_71) (218537, 72830) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_71

private theorem p_direct_check_6_72 (hrows : RowsOK) :
    pieceOK 94240 95893 weights (fun i => rawEntry i 6) (rowsOf r6_72) (180956, 613133) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_72

private theorem p_direct_check_6_73 (hrows : RowsOK) :
    pieceOK 95893 97610 weights (fun i => rawEntry i 6) (rowsOf r6_73) (760227, 866606) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_73

private theorem p_direct_check_6_74 (hrows : RowsOK) :
    pieceOK 97610 99273 weights (fun i => rawEntry i 6) (rowsOf r6_74) (175514, 249866) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_74

private theorem p_direct_check_6_75 (hrows : RowsOK) :
    pieceOK 99273 101002 weights (fun i => rawEntry i 6) (rowsOf r6_75) (1008058, 614160) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_75

private theorem p_direct_check_6_76 (hrows : RowsOK) :
    pieceOK 101002 102682 weights (fun i => rawEntry i 6) (rowsOf r6_76) (613876, 388512) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_76

private theorem p_direct_check_6_77 (hrows : RowsOK) :
    pieceOK 102682 104395 weights (fun i => rawEntry i 6) (rowsOf r6_77) (369852, 580671) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_77

private theorem p_direct_check_6_78 (hrows : RowsOK) :
    pieceOK 104395 106127 weights (fun i => rawEntry i 6) (rowsOf r6_78) (58519, 347058) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_78

private theorem p_direct_check_6_79 (hrows : RowsOK) :
    pieceOK 106127 107889 weights (fun i => rawEntry i 6) (rowsOf r6_79) (903650, 158329) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_79

private theorem p_direct_check_6_80 (hrows : RowsOK) :
    pieceOK 107889 109673 weights (fun i => rawEntry i 6) (rowsOf r6_80) (287482, 227076) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_80

private theorem p_direct_check_6_81 (hrows : RowsOK) :
    pieceOK 109673 111339 weights (fun i => rawEntry i 6) (rowsOf r6_81) (375396, 758017) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_81

private theorem p_direct_check_6_82 (hrows : RowsOK) :
    pieceOK 111339 113108 weights (fun i => rawEntry i 6) (rowsOf r6_82) (426022, 440457) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_82

private theorem p_direct_check_6_83 (hrows : RowsOK) :
    pieceOK 113108 114818 weights (fun i => rawEntry i 6) (rowsOf r6_83) (222173, 371506) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_83

private theorem p_direct_check_6_84 (hrows : RowsOK) :
    pieceOK 114818 116590 weights (fun i => rawEntry i 6) (rowsOf r6_84) (671426, 639774) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_84

private theorem p_direct_check_6_85 (hrows : RowsOK) :
    pieceOK 116590 118445 weights (fun i => rawEntry i 6) (rowsOf r6_85) (142411, 947952) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_85

private theorem p_direct_check_6_86 (hrows : RowsOK) :
    pieceOK 118445 120219 weights (fun i => rawEntry i 6) (rowsOf r6_86) (458583, 793616) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_86

private theorem p_direct_check_6_87 (hrows : RowsOK) :
    pieceOK 120219 121998 weights (fun i => rawEntry i 6) (rowsOf r6_87) (133235, 399528) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_87

private theorem p_direct_check_6_88 (hrows : RowsOK) :
    pieceOK 121998 123803 weights (fun i => rawEntry i 6) (rowsOf r6_88) (951394, 458643) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_88

private theorem p_direct_check_6_89 (hrows : RowsOK) :
    pieceOK 123803 125718 weights (fun i => rawEntry i 6) (rowsOf r6_89) (577349, 961516) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_89

private theorem p_direct_check_6_90 (hrows : RowsOK) :
    pieceOK 125718 127556 weights (fun i => rawEntry i 6) (rowsOf r6_90) (780822, 1040219) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_90

private theorem p_direct_check_6_91 (hrows : RowsOK) :
    pieceOK 127556 129368 weights (fun i => rawEntry i 6) (rowsOf r6_91) (580507, 704113) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_91

private theorem p_direct_check_6_92 (hrows : RowsOK) :
    pieceOK 129368 131307 weights (fun i => rawEntry i 6) (rowsOf r6_92) (476591, 305241) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_92

private theorem p_direct_check_6_93 (hrows : RowsOK) :
    pieceOK 131307 133171 weights (fun i => rawEntry i 6) (rowsOf r6_93) (616699, 33836) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_93

private theorem p_direct_check_6_94 (hrows : RowsOK) :
    pieceOK 133171 149155 weights (fun i => rawEntry i 6) (rowsOf r6_94) (503823, 546036) 193 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_6_94

private theorem combine_6_0 (hrows : RowsOK) :
    pieceOK 0 1936 weights (fun i => rawEntry i 6) (rowsOf (r6_0 ++ r6_1)) (751063, 578544) 1408 = true :=
  pieceOK_join_map (start := 0) (mid := 971) (stop := 1936)
    (f := rowOf) (rs := r6_0) (ss := r6_1)
    (a := (392339, 564569)) (b := (952644, 313001)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_0 hrows) (p_direct_check_6_1 hrows)

private theorem combine_6_1 (hrows : RowsOK) :
    pieceOK 2925 4929 weights (fun i => rawEntry i 6) (rowsOf (r6_3 ++ r6_4)) (284964, 869902) 1408 = true :=
  pieceOK_join_map (start := 2925) (mid := 3907) (stop := 4929)
    (f := rowOf) (rs := r6_3) (ss := r6_4)
    (a := (477495, 163501)) (b := (200723, 800944)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_3 hrows) (p_direct_check_6_4 hrows)

private theorem combine_6_2 (hrows : RowsOK) :
    pieceOK 1936 4929 weights (fun i => rawEntry i 6) (rowsOf (r6_2 ++ (r6_3 ++ r6_4))) (417318, 126928) 2112 = true :=
  pieceOK_join_map (start := 1936) (mid := 2925) (stop := 4929)
    (f := rowOf) (rs := r6_2) (ss := (r6_3 ++ r6_4))
    (a := (132866, 829662)) (b := (284964, 869902)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_2 hrows) (combine_6_1 hrows)

private theorem combine_6_3 (hrows : RowsOK) :
    pieceOK 0 4929 weights (fun i => rawEntry i 6) (rowsOf ((r6_0 ++ r6_1) ++ (r6_2 ++ (r6_3 ++ r6_4)))) (863217, 747558) 3520 = true :=
  pieceOK_join_map (start := 0) (mid := 1936) (stop := 4929)
    (f := rowOf) (rs := (r6_0 ++ r6_1)) (ss := (r6_2 ++ (r6_3 ++ r6_4)))
    (a := (751063, 578544)) (b := (417318, 126928)) (k := 1408) (l := 2112)
    (by decide) (by decide) (combine_6_0 hrows) (combine_6_2 hrows)

private theorem combine_6_4 (hrows : RowsOK) :
    pieceOK 5952 8017 weights (fun i => rawEntry i 6) (rowsOf (r6_6 ++ r6_7)) (110627, 5734) 1408 = true :=
  pieceOK_join_map (start := 5952) (mid := 7004) (stop := 8017)
    (f := rowOf) (rs := r6_6) (ss := r6_7)
    (a := (401101, 489544)) (b := (503534, 90338)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_6 hrows) (p_direct_check_6_7 hrows)

private theorem combine_6_5 (hrows : RowsOK) :
    pieceOK 4929 8017 weights (fun i => rawEntry i 6) (rowsOf (r6_5 ++ (r6_6 ++ r6_7))) (533990, 568753) 2112 = true :=
  pieceOK_join_map (start := 4929) (mid := 5952) (stop := 8017)
    (f := rowOf) (rs := r6_5) (ss := (r6_6 ++ r6_7))
    (a := (628165, 601046)) (b := (110627, 5734)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_5 hrows) (combine_6_4 hrows)

private theorem combine_6_6 (hrows : RowsOK) :
    pieceOK 9090 11261 weights (fun i => rawEntry i 6) (rowsOf (r6_9 ++ r6_10)) (512523, 1030364) 1408 = true :=
  pieceOK_join_map (start := 9090) (mid := 10176) (stop := 11261)
    (f := rowOf) (rs := r6_9) (ss := r6_10)
    (a := (885054, 963724)) (b := (676661, 593252)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_9 hrows) (p_direct_check_6_10 hrows)

private theorem combine_6_7 (hrows : RowsOK) :
    pieceOK 8017 11261 weights (fun i => rawEntry i 6) (rowsOf (r6_8 ++ (r6_9 ++ r6_10))) (1029121, 294649) 2112 = true :=
  pieceOK_join_map (start := 8017) (mid := 9090) (stop := 11261)
    (f := rowOf) (rs := r6_8) (ss := (r6_9 ++ r6_10))
    (a := (550410, 754735)) (b := (512523, 1030364)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_8 hrows) (combine_6_6 hrows)

private theorem combine_6_8 (hrows : RowsOK) :
    pieceOK 4929 11261 weights (fun i => rawEntry i 6) (rowsOf ((r6_5 ++ (r6_6 ++ r6_7)) ++ (r6_8 ++ (r6_9 ++ r6_10)))) (496103, 325448) 4224 = true :=
  pieceOK_join_map (start := 4929) (mid := 8017) (stop := 11261)
    (f := rowOf) (rs := (r6_5 ++ (r6_6 ++ r6_7))) (ss := (r6_8 ++ (r6_9 ++ r6_10)))
    (a := (533990, 568753)) (b := (1029121, 294649)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_5 hrows) (combine_6_7 hrows)

private theorem combine_6_9 (hrows : RowsOK) :
    pieceOK 0 11261 weights (fun i => rawEntry i 6) (rowsOf (((r6_0 ++ r6_1) ++ (r6_2 ++ (r6_3 ++ r6_4))) ++ ((r6_5 ++ (r6_6 ++ r6_7)) ++ (r6_8 ++ (r6_9 ++ r6_10))))) (702998, 695951) 7744 = true :=
  pieceOK_join_map (start := 0) (mid := 4929) (stop := 11261)
    (f := rowOf) (rs := ((r6_0 ++ r6_1) ++ (r6_2 ++ (r6_3 ++ r6_4)))) (ss := ((r6_5 ++ (r6_6 ++ r6_7)) ++ (r6_8 ++ (r6_9 ++ r6_10))))
    (a := (863217, 747558)) (b := (496103, 325448)) (k := 3520) (l := 4224)
    (by decide) (by decide) (combine_6_3 hrows) (combine_6_8 hrows)

private theorem combine_6_10 (hrows : RowsOK) :
    pieceOK 12334 14464 weights (fun i => rawEntry i 6) (rowsOf (r6_12 ++ r6_13)) (244926, 173125) 1408 = true :=
  pieceOK_join_map (start := 12334) (mid := 13399) (stop := 14464)
    (f := rowOf) (rs := r6_12) (ss := r6_13)
    (a := (278414, 865241)) (b := (492336, 758940)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_12 hrows) (p_direct_check_6_13 hrows)

private theorem combine_6_11 (hrows : RowsOK) :
    pieceOK 11261 14464 weights (fun i => rawEntry i 6) (rowsOf (r6_11 ++ (r6_12 ++ r6_13))) (645391, 34231) 2112 = true :=
  pieceOK_join_map (start := 11261) (mid := 12334) (stop := 14464)
    (f := rowOf) (rs := r6_11) (ss := (r6_12 ++ r6_13))
    (a := (681393, 1346)) (b := (244926, 173125)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_11 hrows) (combine_6_10 hrows)

private theorem combine_6_12 (hrows : RowsOK) :
    pieceOK 15574 17843 weights (fun i => rawEntry i 6) (rowsOf (r6_15 ++ r6_16)) (883671, 518468) 1408 = true :=
  pieceOK_join_map (start := 15574) (mid := 16698) (stop := 17843)
    (f := rowOf) (rs := r6_15) (ss := r6_16)
    (a := (302553, 80923)) (b := (648718, 414039)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_15 hrows) (p_direct_check_6_16 hrows)

private theorem combine_6_13 (hrows : RowsOK) :
    pieceOK 14464 17843 weights (fun i => rawEntry i 6) (rowsOf (r6_14 ++ (r6_15 ++ r6_16))) (502061, 497024) 2112 = true :=
  pieceOK_join_map (start := 14464) (mid := 15574) (stop := 17843)
    (f := rowOf) (rs := r6_14) (ss := (r6_15 ++ r6_16))
    (a := (709370, 536086)) (b := (883671, 518468)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_14 hrows) (combine_6_12 hrows)

private theorem combine_6_14 (hrows : RowsOK) :
    pieceOK 11261 17843 weights (fun i => rawEntry i 6) (rowsOf ((r6_11 ++ (r6_12 ++ r6_13)) ++ (r6_14 ++ (r6_15 ++ r6_16)))) (946210, 432442) 4224 = true :=
  pieceOK_join_map (start := 11261) (mid := 14464) (stop := 17843)
    (f := rowOf) (rs := (r6_11 ++ (r6_12 ++ r6_13))) (ss := (r6_14 ++ (r6_15 ++ r6_16)))
    (a := (645391, 34231)) (b := (502061, 497024)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_11 hrows) (combine_6_13 hrows)

private theorem combine_6_15 (hrows : RowsOK) :
    pieceOK 18990 21312 weights (fun i => rawEntry i 6) (rowsOf (r6_18 ++ r6_19)) (720009, 893449) 1408 = true :=
  pieceOK_join_map (start := 18990) (mid := 20166) (stop := 21312)
    (f := rowOf) (rs := r6_18) (ss := r6_19)
    (a := (791785, 423405)) (b := (452704, 1038212)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_18 hrows) (p_direct_check_6_19 hrows)

private theorem combine_6_16 (hrows : RowsOK) :
    pieceOK 17843 21312 weights (fun i => rawEntry i 6) (rowsOf (r6_17 ++ (r6_18 ++ r6_19))) (754803, 177911) 2112 = true :=
  pieceOK_join_map (start := 17843) (mid := 18990) (stop := 21312)
    (f := rowOf) (rs := r6_17) (ss := (r6_18 ++ r6_19))
    (a := (96506, 1010806)) (b := (720009, 893449)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_17 hrows) (combine_6_15 hrows)

private theorem combine_6_17 (hrows : RowsOK) :
    pieceOK 22508 24877 weights (fun i => rawEntry i 6) (rowsOf (r6_21 ++ r6_22)) (224640, 1037183) 1408 = true :=
  pieceOK_join_map (start := 22508) (mid := 23689) (stop := 24877)
    (f := rowOf) (rs := r6_21) (ss := r6_22)
    (a := (979213, 905446)) (b := (892045, 955284)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_21 hrows) (p_direct_check_6_22 hrows)

private theorem combine_6_18 (hrows : RowsOK) :
    pieceOK 21312 24877 weights (fun i => rawEntry i 6) (rowsOf (r6_20 ++ (r6_21 ++ r6_22))) (845199, 202772) 2112 = true :=
  pieceOK_join_map (start := 21312) (mid := 22508) (stop := 24877)
    (f := rowOf) (rs := r6_20) (ss := (r6_21 ++ r6_22))
    (a := (1017871, 1033067)) (b := (224640, 1037183)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_20 hrows) (combine_6_17 hrows)

private theorem combine_6_19 (hrows : RowsOK) :
    pieceOK 17843 24877 weights (fun i => rawEntry i 6) (rowsOf ((r6_17 ++ (r6_18 ++ r6_19)) ++ (r6_20 ++ (r6_21 ++ r6_22)))) (483836, 600800) 4224 = true :=
  pieceOK_join_map (start := 17843) (mid := 21312) (stop := 24877)
    (f := rowOf) (rs := (r6_17 ++ (r6_18 ++ r6_19))) (ss := (r6_20 ++ (r6_21 ++ r6_22)))
    (a := (754803, 177911)) (b := (845199, 202772)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_16 hrows) (combine_6_18 hrows)

private theorem combine_6_20 (hrows : RowsOK) :
    pieceOK 11261 24877 weights (fun i => rawEntry i 6) (rowsOf (((r6_11 ++ (r6_12 ++ r6_13)) ++ (r6_14 ++ (r6_15 ++ r6_16))) ++ ((r6_17 ++ (r6_18 ++ r6_19)) ++ (r6_20 ++ (r6_21 ++ r6_22))))) (594398, 644090) 8448 = true :=
  pieceOK_join_map (start := 11261) (mid := 17843) (stop := 24877)
    (f := rowOf) (rs := ((r6_11 ++ (r6_12 ++ r6_13)) ++ (r6_14 ++ (r6_15 ++ r6_16)))) (ss := ((r6_17 ++ (r6_18 ++ r6_19)) ++ (r6_20 ++ (r6_21 ++ r6_22))))
    (a := (946210, 432442)) (b := (483836, 600800)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_6_14 hrows) (combine_6_19 hrows)

private theorem combine_6_21 (hrows : RowsOK) :
    pieceOK 0 24877 weights (fun i => rawEntry i 6) (rowsOf ((((r6_0 ++ r6_1) ++ (r6_2 ++ (r6_3 ++ r6_4))) ++ ((r6_5 ++ (r6_6 ++ r6_7)) ++ (r6_8 ++ (r6_9 ++ r6_10)))) ++ (((r6_11 ++ (r6_12 ++ r6_13)) ++ (r6_14 ++ (r6_15 ++ r6_16))) ++ ((r6_17 ++ (r6_18 ++ r6_19)) ++ (r6_20 ++ (r6_21 ++ r6_22)))))) (240584, 744803) 16192 = true :=
  pieceOK_join_map (start := 0) (mid := 11261) (stop := 24877)
    (f := rowOf) (rs := (((r6_0 ++ r6_1) ++ (r6_2 ++ (r6_3 ++ r6_4))) ++ ((r6_5 ++ (r6_6 ++ r6_7)) ++ (r6_8 ++ (r6_9 ++ r6_10))))) (ss := (((r6_11 ++ (r6_12 ++ r6_13)) ++ (r6_14 ++ (r6_15 ++ r6_16))) ++ ((r6_17 ++ (r6_18 ++ r6_19)) ++ (r6_20 ++ (r6_21 ++ r6_22)))))
    (a := (702998, 695951)) (b := (594398, 644090)) (k := 7744) (l := 8448)
    (by decide) (by decide) (combine_6_9 hrows) (combine_6_20 hrows)

private theorem combine_6_22 (hrows : RowsOK) :
    pieceOK 26039 28458 weights (fun i => rawEntry i 6) (rowsOf (r6_24 ++ r6_25)) (385262, 767005) 1408 = true :=
  pieceOK_join_map (start := 26039) (mid := 27228) (stop := 28458)
    (f := rowOf) (rs := r6_24) (ss := r6_25)
    (a := (726276, 653465)) (b := (980458, 547204)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_24 hrows) (p_direct_check_6_25 hrows)

private theorem combine_6_23 (hrows : RowsOK) :
    pieceOK 24877 28458 weights (fun i => rawEntry i 6) (rowsOf (r6_23 ++ (r6_24 ++ r6_25))) (329475, 894985) 2112 = true :=
  pieceOK_join_map (start := 24877) (mid := 26039) (stop := 28458)
    (f := rowOf) (rs := r6_23) (ss := (r6_24 ++ r6_25))
    (a := (59373, 457976)) (b := (385262, 767005)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_23 hrows) (combine_6_22 hrows)

private theorem combine_6_24 (hrows : RowsOK) :
    pieceOK 29637 32174 weights (fun i => rawEntry i 6) (rowsOf (r6_27 ++ r6_28)) (352283, 423009) 1408 = true :=
  pieceOK_join_map (start := 29637) (mid := 30894) (stop := 32174)
    (f := rowOf) (rs := r6_27) (ss := r6_28)
    (a := (19412, 578164)) (b := (338895, 962001)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_27 hrows) (p_direct_check_6_28 hrows)

private theorem combine_6_25 (hrows : RowsOK) :
    pieceOK 28458 32174 weights (fun i => rawEntry i 6) (rowsOf (r6_26 ++ (r6_27 ++ r6_28))) (838303, 1024940) 2112 = true :=
  pieceOK_join_map (start := 28458) (mid := 29637) (stop := 32174)
    (f := rowOf) (rs := r6_26) (ss := (r6_27 ++ r6_28))
    (a := (633476, 587725)) (b := (352283, 423009)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_26 hrows) (combine_6_24 hrows)

private theorem combine_6_26 (hrows : RowsOK) :
    pieceOK 24877 32174 weights (fun i => rawEntry i 6) (rowsOf ((r6_23 ++ (r6_24 ++ r6_25)) ++ (r6_26 ++ (r6_27 ++ r6_28)))) (642460, 395686) 4224 = true :=
  pieceOK_join_map (start := 24877) (mid := 28458) (stop := 32174)
    (f := rowOf) (rs := (r6_23 ++ (r6_24 ++ r6_25))) (ss := (r6_26 ++ (r6_27 ++ r6_28)))
    (a := (329475, 894985)) (b := (838303, 1024940)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_23 hrows) (combine_6_25 hrows)

private theorem combine_6_27 (hrows : RowsOK) :
    pieceOK 33471 35993 weights (fun i => rawEntry i 6) (rowsOf (r6_30 ++ r6_31)) (520760, 32068) 1408 = true :=
  pieceOK_join_map (start := 33471) (mid := 34707) (stop := 35993)
    (f := rowOf) (rs := r6_30) (ss := r6_31)
    (a := (205528, 792454)) (b := (315616, 813570)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_30 hrows) (p_direct_check_6_31 hrows)

private theorem combine_6_28 (hrows : RowsOK) :
    pieceOK 32174 35993 weights (fun i => rawEntry i 6) (rowsOf (r6_29 ++ (r6_30 ++ r6_31))) (1043295, 159051) 2112 = true :=
  pieceOK_join_map (start := 32174) (mid := 33471) (stop := 35993)
    (f := rowOf) (rs := r6_29) (ss := (r6_30 ++ r6_31))
    (a := (530791, 131119)) (b := (520760, 32068)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_29 hrows) (combine_6_27 hrows)

private theorem combine_6_29 (hrows : RowsOK) :
    pieceOK 37243 39811 weights (fun i => rawEntry i 6) (rowsOf (r6_33 ++ r6_34)) (573348, 678557) 1408 = true :=
  pieceOK_join_map (start := 37243) (mid := 38511) (stop := 39811)
    (f := rowOf) (rs := r6_33) (ss := r6_34)
    (a := (349403, 1042878)) (b := (912255, 62328)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_33 hrows) (p_direct_check_6_34 hrows)

private theorem combine_6_30 (hrows : RowsOK) :
    pieceOK 35993 39811 weights (fun i => rawEntry i 6) (rowsOf (r6_32 ++ (r6_33 ++ r6_34))) (99303, 564445) 2112 = true :=
  pieceOK_join_map (start := 35993) (mid := 37243) (stop := 39811)
    (f := rowOf) (rs := r6_32) (ss := (r6_33 ++ r6_34))
    (a := (605251, 719424)) (b := (573348, 678557)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_32 hrows) (combine_6_29 hrows)

private theorem combine_6_31 (hrows : RowsOK) :
    pieceOK 32174 39811 weights (fun i => rawEntry i 6) (rowsOf ((r6_29 ++ (r6_30 ++ r6_31)) ++ (r6_32 ++ (r6_33 ++ r6_34)))) (944312, 750289) 4224 = true :=
  pieceOK_join_map (start := 32174) (mid := 35993) (stop := 39811)
    (f := rowOf) (rs := (r6_29 ++ (r6_30 ++ r6_31))) (ss := (r6_32 ++ (r6_33 ++ r6_34)))
    (a := (1043295, 159051)) (b := (99303, 564445)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_28 hrows) (combine_6_30 hrows)

private theorem combine_6_32 (hrows : RowsOK) :
    pieceOK 24877 39811 weights (fun i => rawEntry i 6) (rowsOf (((r6_23 ++ (r6_24 ++ r6_25)) ++ (r6_26 ++ (r6_27 ++ r6_28))) ++ ((r6_29 ++ (r6_30 ++ r6_31)) ++ (r6_32 ++ (r6_33 ++ r6_34))))) (501028, 340975) 8448 = true :=
  pieceOK_join_map (start := 24877) (mid := 32174) (stop := 39811)
    (f := rowOf) (rs := ((r6_23 ++ (r6_24 ++ r6_25)) ++ (r6_26 ++ (r6_27 ++ r6_28)))) (ss := ((r6_29 ++ (r6_30 ++ r6_31)) ++ (r6_32 ++ (r6_33 ++ r6_34))))
    (a := (642460, 395686)) (b := (944312, 750289)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_6_26 hrows) (combine_6_31 hrows)

private theorem combine_6_33 (hrows : RowsOK) :
    pieceOK 41168 43709 weights (fun i => rawEntry i 6) (rowsOf (r6_36 ++ r6_37)) (164745, 961758) 1408 = true :=
  pieceOK_join_map (start := 41168) (mid := 42427) (stop := 43709)
    (f := rowOf) (rs := r6_36) (ss := r6_37)
    (a := (802795, 742618)) (b := (965730, 640102)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_36 hrows) (p_direct_check_6_37 hrows)

private theorem combine_6_34 (hrows : RowsOK) :
    pieceOK 39811 43709 weights (fun i => rawEntry i 6) (rowsOf (r6_35 ++ (r6_36 ++ r6_37))) (766750, 374199) 2112 = true :=
  pieceOK_join_map (start := 39811) (mid := 41168) (stop := 43709)
    (f := rowOf) (rs := r6_35) (ss := (r6_36 ++ r6_37))
    (a := (602263, 727528)) (b := (164745, 961758)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_35 hrows) (combine_6_33 hrows)

private theorem combine_6_35 (hrows : RowsOK) :
    pieceOK 45097 47790 weights (fun i => rawEntry i 6) (rowsOf (r6_39 ++ r6_40)) (282199, 27507) 1408 = true :=
  pieceOK_join_map (start := 45097) (mid := 46431) (stop := 47790)
    (f := rowOf) (rs := r6_39) (ss := r6_40)
    (a := (145516, 862715)) (b := (423483, 1012384)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_39 hrows) (p_direct_check_6_40 hrows)

private theorem combine_6_36 (hrows : RowsOK) :
    pieceOK 43709 47790 weights (fun i => rawEntry i 6) (rowsOf (r6_38 ++ (r6_39 ++ r6_40))) (793036, 1004890) 2112 = true :=
  pieceOK_join_map (start := 43709) (mid := 45097) (stop := 47790)
    (f := rowOf) (rs := r6_38) (ss := (r6_39 ++ r6_40))
    (a := (546715, 1013818)) (b := (282199, 27507)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_38 hrows) (combine_6_35 hrows)

private theorem combine_6_37 (hrows : RowsOK) :
    pieceOK 39811 47790 weights (fun i => rawEntry i 6) (rowsOf ((r6_35 ++ (r6_36 ++ r6_37)) ++ (r6_38 ++ (r6_39 ++ r6_40)))) (502482, 192993) 4224 = true :=
  pieceOK_join_map (start := 39811) (mid := 43709) (stop := 47790)
    (f := rowOf) (rs := (r6_35 ++ (r6_36 ++ r6_37))) (ss := (r6_38 ++ (r6_39 ++ r6_40)))
    (a := (766750, 374199)) (b := (793036, 1004890)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_34 hrows) (combine_6_36 hrows)

private theorem combine_6_38 (hrows : RowsOK) :
    pieceOK 49151 51881 weights (fun i => rawEntry i 6) (rowsOf (r6_42 ++ r6_43)) (418084, 398696) 1408 = true :=
  pieceOK_join_map (start := 49151) (mid := 50495) (stop := 51881)
    (f := rowOf) (rs := r6_42) (ss := r6_43)
    (a := (934192, 604248)) (b := (532500, 470304)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_42 hrows) (p_direct_check_6_43 hrows)

private theorem combine_6_39 (hrows : RowsOK) :
    pieceOK 47790 51881 weights (fun i => rawEntry i 6) (rowsOf (r6_41 ++ (r6_42 ++ r6_43))) (712754, 969057) 2112 = true :=
  pieceOK_join_map (start := 47790) (mid := 49151) (stop := 51881)
    (f := rowOf) (rs := r6_41) (ss := (r6_42 ++ r6_43))
    (a := (819478, 843021)) (b := (418084, 398696)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_41 hrows) (combine_6_38 hrows)

private theorem combine_6_40 (hrows : RowsOK) :
    pieceOK 53230 56023 weights (fun i => rawEntry i 6) (rowsOf (r6_45 ++ r6_46)) (699250, 414074) 1408 = true :=
  pieceOK_join_map (start := 53230) (mid := 54659) (stop := 56023)
    (f := rowOf) (rs := r6_45) (ss := r6_46)
    (a := (183103, 510180)) (b := (548941, 121235)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_45 hrows) (p_direct_check_6_46 hrows)

private theorem combine_6_41 (hrows : RowsOK) :
    pieceOK 51881 56023 weights (fun i => rawEntry i 6) (rowsOf (r6_44 ++ (r6_45 ++ r6_46))) (424463, 876926) 2112 = true :=
  pieceOK_join_map (start := 51881) (mid := 53230) (stop := 56023)
    (f := rowOf) (rs := r6_44) (ss := (r6_45 ++ r6_46))
    (a := (840061, 242036)) (b := (699250, 414074)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_44 hrows) (combine_6_40 hrows)

private theorem combine_6_42 (hrows : RowsOK) :
    pieceOK 47790 56023 weights (fun i => rawEntry i 6) (rowsOf ((r6_41 ++ (r6_42 ++ r6_43)) ++ (r6_44 ++ (r6_45 ++ r6_46)))) (825917, 116765) 4224 = true :=
  pieceOK_join_map (start := 47790) (mid := 51881) (stop := 56023)
    (f := rowOf) (rs := (r6_41 ++ (r6_42 ++ r6_43))) (ss := (r6_44 ++ (r6_45 ++ r6_46)))
    (a := (712754, 969057)) (b := (424463, 876926)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_39 hrows) (combine_6_41 hrows)

private theorem combine_6_43 (hrows : RowsOK) :
    pieceOK 39811 56023 weights (fun i => rawEntry i 6) (rowsOf (((r6_35 ++ (r6_36 ++ r6_37)) ++ (r6_38 ++ (r6_39 ++ r6_40))) ++ ((r6_41 ++ (r6_42 ++ r6_43)) ++ (r6_44 ++ (r6_45 ++ r6_46))))) (733423, 504812) 8448 = true :=
  pieceOK_join_map (start := 39811) (mid := 47790) (stop := 56023)
    (f := rowOf) (rs := ((r6_35 ++ (r6_36 ++ r6_37)) ++ (r6_38 ++ (r6_39 ++ r6_40)))) (ss := ((r6_41 ++ (r6_42 ++ r6_43)) ++ (r6_44 ++ (r6_45 ++ r6_46))))
    (a := (502482, 192993)) (b := (825917, 116765)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_6_37 hrows) (combine_6_42 hrows)

private theorem combine_6_44 (hrows : RowsOK) :
    pieceOK 24877 56023 weights (fun i => rawEntry i 6) (rowsOf ((((r6_23 ++ (r6_24 ++ r6_25)) ++ (r6_26 ++ (r6_27 ++ r6_28))) ++ ((r6_29 ++ (r6_30 ++ r6_31)) ++ (r6_32 ++ (r6_33 ++ r6_34)))) ++ (((r6_35 ++ (r6_36 ++ r6_37)) ++ (r6_38 ++ (r6_39 ++ r6_40))) ++ ((r6_41 ++ (r6_42 ++ r6_43)) ++ (r6_44 ++ (r6_45 ++ r6_46)))))) (824779, 106535) 16896 = true :=
  pieceOK_join_map (start := 24877) (mid := 39811) (stop := 56023)
    (f := rowOf) (rs := (((r6_23 ++ (r6_24 ++ r6_25)) ++ (r6_26 ++ (r6_27 ++ r6_28))) ++ ((r6_29 ++ (r6_30 ++ r6_31)) ++ (r6_32 ++ (r6_33 ++ r6_34))))) (ss := (((r6_35 ++ (r6_36 ++ r6_37)) ++ (r6_38 ++ (r6_39 ++ r6_40))) ++ ((r6_41 ++ (r6_42 ++ r6_43)) ++ (r6_44 ++ (r6_45 ++ r6_46)))))
    (a := (501028, 340975)) (b := (733423, 504812)) (k := 8448) (l := 8448)
    (by decide) (by decide) (combine_6_32 hrows) (combine_6_43 hrows)

private theorem combine_6_45 (hrows : RowsOK) :
    pieceOK 0 56023 weights (fun i => rawEntry i 6) (rowsOf (((((r6_0 ++ r6_1) ++ (r6_2 ++ (r6_3 ++ r6_4))) ++ ((r6_5 ++ (r6_6 ++ r6_7)) ++ (r6_8 ++ (r6_9 ++ r6_10)))) ++ (((r6_11 ++ (r6_12 ++ r6_13)) ++ (r6_14 ++ (r6_15 ++ r6_16))) ++ ((r6_17 ++ (r6_18 ++ r6_19)) ++ (r6_20 ++ (r6_21 ++ r6_22))))) ++ ((((r6_23 ++ (r6_24 ++ r6_25)) ++ (r6_26 ++ (r6_27 ++ r6_28))) ++ ((r6_29 ++ (r6_30 ++ r6_31)) ++ (r6_32 ++ (r6_33 ++ r6_34)))) ++ (((r6_35 ++ (r6_36 ++ r6_37)) ++ (r6_38 ++ (r6_39 ++ r6_40))) ++ ((r6_41 ++ (r6_42 ++ r6_43)) ++ (r6_44 ++ (r6_45 ++ r6_46))))))) (998915, 687244) 33088 = true :=
  pieceOK_join_map (start := 0) (mid := 24877) (stop := 56023)
    (f := rowOf) (rs := ((((r6_0 ++ r6_1) ++ (r6_2 ++ (r6_3 ++ r6_4))) ++ ((r6_5 ++ (r6_6 ++ r6_7)) ++ (r6_8 ++ (r6_9 ++ r6_10)))) ++ (((r6_11 ++ (r6_12 ++ r6_13)) ++ (r6_14 ++ (r6_15 ++ r6_16))) ++ ((r6_17 ++ (r6_18 ++ r6_19)) ++ (r6_20 ++ (r6_21 ++ r6_22)))))) (ss := ((((r6_23 ++ (r6_24 ++ r6_25)) ++ (r6_26 ++ (r6_27 ++ r6_28))) ++ ((r6_29 ++ (r6_30 ++ r6_31)) ++ (r6_32 ++ (r6_33 ++ r6_34)))) ++ (((r6_35 ++ (r6_36 ++ r6_37)) ++ (r6_38 ++ (r6_39 ++ r6_40))) ++ ((r6_41 ++ (r6_42 ++ r6_43)) ++ (r6_44 ++ (r6_45 ++ r6_46))))))
    (a := (240584, 744803)) (b := (824779, 106535)) (k := 16192) (l := 16896)
    (by decide) (by decide) (combine_6_21 hrows) (combine_6_44 hrows)

private theorem combine_6_46 (hrows : RowsOK) :
    pieceOK 57473 60350 weights (fun i => rawEntry i 6) (rowsOf (r6_48 ++ r6_49)) (759601, 832641) 1408 = true :=
  pieceOK_join_map (start := 57473) (mid := 58920) (stop := 60350)
    (f := rowOf) (rs := r6_48) (ss := r6_49)
    (a := (628149, 227813)) (b := (131716, 1035744)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_48 hrows) (p_direct_check_6_49 hrows)

private theorem combine_6_47 (hrows : RowsOK) :
    pieceOK 56023 60350 weights (fun i => rawEntry i 6) (rowsOf (r6_47 ++ (r6_48 ++ r6_49))) (988873, 637092) 2112 = true :=
  pieceOK_join_map (start := 56023) (mid := 57473) (stop := 60350)
    (f := rowOf) (rs := r6_47) (ss := (r6_48 ++ r6_49))
    (a := (295416, 363797)) (b := (759601, 832641)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_47 hrows) (combine_6_46 hrows)

private theorem combine_6_48 (hrows : RowsOK) :
    pieceOK 61779 64710 weights (fun i => rawEntry i 6) (rowsOf (r6_51 ++ r6_52)) (532004, 633987) 1408 = true :=
  pieceOK_join_map (start := 61779) (mid := 63248) (stop := 64710)
    (f := rowOf) (rs := r6_51) (ss := r6_52)
    (a := (659897, 814662)) (b := (135069, 508764)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_51 hrows) (p_direct_check_6_52 hrows)

private theorem combine_6_49 (hrows : RowsOK) :
    pieceOK 60350 64710 weights (fun i => rawEntry i 6) (rowsOf (r6_50 ++ (r6_51 ++ r6_52))) (521557, 252920) 2112 = true :=
  pieceOK_join_map (start := 60350) (mid := 61779) (stop := 64710)
    (f := rowOf) (rs := r6_50) (ss := (r6_51 ++ r6_52))
    (a := (1043313, 163163)) (b := (532004, 633987)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_50 hrows) (combine_6_48 hrows)

private theorem combine_6_50 (hrows : RowsOK) :
    pieceOK 56023 64710 weights (fun i => rawEntry i 6) (rowsOf ((r6_47 ++ (r6_48 ++ r6_49)) ++ (r6_50 ++ (r6_51 ++ r6_52)))) (582556, 882461) 4224 = true :=
  pieceOK_join_map (start := 56023) (mid := 60350) (stop := 64710)
    (f := rowOf) (rs := (r6_47 ++ (r6_48 ++ r6_49))) (ss := (r6_50 ++ (r6_51 ++ r6_52)))
    (a := (988873, 637092)) (b := (521557, 252920)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_47 hrows) (combine_6_49 hrows)

private theorem combine_6_51 (hrows : RowsOK) :
    pieceOK 66222 69253 weights (fun i => rawEntry i 6) (rowsOf (r6_54 ++ r6_55)) (854396, 948033) 1408 = true :=
  pieceOK_join_map (start := 66222) (mid := 67690) (stop := 69253)
    (f := rowOf) (rs := r6_54) (ss := r6_55)
    (a := (424984, 459022)) (b := (750948, 721487)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_54 hrows) (p_direct_check_6_55 hrows)

private theorem combine_6_52 (hrows : RowsOK) :
    pieceOK 64710 69253 weights (fun i => rawEntry i 6) (rowsOf (r6_53 ++ (r6_54 ++ r6_55))) (1041306, 142172) 2112 = true :=
  pieceOK_join_map (start := 64710) (mid := 66222) (stop := 69253)
    (f := rowOf) (rs := r6_53) (ss := (r6_54 ++ r6_55))
    (a := (191206, 808057)) (b := (854396, 948033)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_53 hrows) (combine_6_51 hrows)

private theorem combine_6_53 (hrows : RowsOK) :
    pieceOK 70790 73788 weights (fun i => rawEntry i 6) (rowsOf (r6_57 ++ r6_58)) (10016, 678836) 1408 = true :=
  pieceOK_join_map (start := 70790) (mid := 72258) (stop := 73788)
    (f := rowOf) (rs := r6_57) (ss := r6_58)
    (a := (814129, 162744)) (b := (805649, 288797)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_57 hrows) (p_direct_check_6_58 hrows)

private theorem combine_6_54 (hrows : RowsOK) :
    pieceOK 69253 73788 weights (fun i => rawEntry i 6) (rowsOf (r6_56 ++ (r6_57 ++ r6_58))) (43896, 818512) 2112 = true :=
  pieceOK_join_map (start := 69253) (mid := 70790) (stop := 73788)
    (f := rowOf) (rs := r6_56) (ss := (r6_57 ++ r6_58))
    (a := (35928, 402148)) (b := (10016, 678836)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_56 hrows) (combine_6_53 hrows)

private theorem combine_6_55 (hrows : RowsOK) :
    pieceOK 64710 73788 weights (fun i => rawEntry i 6) (rowsOf ((r6_53 ++ (r6_54 ++ r6_55)) ++ (r6_56 ++ (r6_57 ++ r6_58)))) (1001698, 980244) 4224 = true :=
  pieceOK_join_map (start := 64710) (mid := 69253) (stop := 73788)
    (f := rowOf) (rs := (r6_53 ++ (r6_54 ++ r6_55))) (ss := (r6_56 ++ (r6_57 ++ r6_58)))
    (a := (1041306, 142172)) (b := (43896, 818512)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_52 hrows) (combine_6_54 hrows)

private theorem combine_6_56 (hrows : RowsOK) :
    pieceOK 56023 73788 weights (fun i => rawEntry i 6) (rowsOf (((r6_47 ++ (r6_48 ++ r6_49)) ++ (r6_50 ++ (r6_51 ++ r6_52))) ++ ((r6_53 ++ (r6_54 ++ r6_55)) ++ (r6_56 ++ (r6_57 ++ r6_58))))) (502654, 770697) 8448 = true :=
  pieceOK_join_map (start := 56023) (mid := 64710) (stop := 73788)
    (f := rowOf) (rs := ((r6_47 ++ (r6_48 ++ r6_49)) ++ (r6_50 ++ (r6_51 ++ r6_52)))) (ss := ((r6_53 ++ (r6_54 ++ r6_55)) ++ (r6_56 ++ (r6_57 ++ r6_58))))
    (a := (582556, 882461)) (b := (1001698, 980244)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_6_50 hrows) (combine_6_55 hrows)

private theorem combine_6_57 (hrows : RowsOK) :
    pieceOK 75352 78355 weights (fun i => rawEntry i 6) (rowsOf (r6_60 ++ r6_61)) (832763, 1045051) 1408 = true :=
  pieceOK_join_map (start := 75352) (mid := 76848) (stop := 78355)
    (f := rowOf) (rs := r6_60) (ss := r6_61)
    (a := (363455, 341534)) (b := (606020, 773921)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_60 hrows) (p_direct_check_6_61 hrows)

private theorem combine_6_58 (hrows : RowsOK) :
    pieceOK 73788 78355 weights (fun i => rawEntry i 6) (rowsOf (r6_59 ++ (r6_60 ++ r6_61))) (980467, 462040) 2112 = true :=
  pieceOK_join_map (start := 73788) (mid := 75352) (stop := 78355)
    (f := rowOf) (rs := r6_59) (ss := (r6_60 ++ r6_61))
    (a := (147720, 589547)) (b := (832763, 1045051)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_59 hrows) (combine_6_57 hrows)

private theorem combine_6_59 (hrows : RowsOK) :
    pieceOK 79931 83067 weights (fun i => rawEntry i 6) (rowsOf (r6_63 ++ r6_64)) (715264, 78172) 1408 = true :=
  pieceOK_join_map (start := 79931) (mid := 81429) (stop := 83067)
    (f := rowOf) (rs := r6_63) (ss := r6_64)
    (a := (828774, 22458)) (b := (413542, 353152)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_63 hrows) (p_direct_check_6_64 hrows)

private theorem combine_6_60 (hrows : RowsOK) :
    pieceOK 78355 83067 weights (fun i => rawEntry i 6) (rowsOf (r6_62 ++ (r6_63 ++ r6_64))) (71248, 286108) 2112 = true :=
  pieceOK_join_map (start := 78355) (mid := 79931) (stop := 83067)
    (f := rowOf) (rs := r6_62) (ss := (r6_63 ++ r6_64))
    (a := (785488, 1017024)) (b := (715264, 78172)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_62 hrows) (combine_6_59 hrows)

private theorem combine_6_61 (hrows : RowsOK) :
    pieceOK 73788 83067 weights (fun i => rawEntry i 6) (rowsOf ((r6_59 ++ (r6_60 ++ r6_61)) ++ (r6_62 ++ (r6_63 ++ r6_64)))) (1041315, 214292) 4224 = true :=
  pieceOK_join_map (start := 73788) (mid := 78355) (stop := 83067)
    (f := rowOf) (rs := (r6_59 ++ (r6_60 ++ r6_61))) (ss := (r6_62 ++ (r6_63 ++ r6_64)))
    (a := (980467, 462040)) (b := (71248, 286108)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_58 hrows) (combine_6_60 hrows)

private theorem combine_6_62 (hrows : RowsOK) :
    pieceOK 84622 87845 weights (fun i => rawEntry i 6) (rowsOf (r6_66 ++ r6_67)) (192129, 442588) 1408 = true :=
  pieceOK_join_map (start := 84622) (mid := 86249) (stop := 87845)
    (f := rowOf) (rs := r6_66) (ss := r6_67)
    (a := (747873, 809183)) (b := (624608, 235875)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_66 hrows) (p_direct_check_6_67 hrows)

private theorem combine_6_63 (hrows : RowsOK) :
    pieceOK 83067 87845 weights (fun i => rawEntry i 6) (rowsOf (r6_65 ++ (r6_66 ++ r6_67))) (17258, 387138) 2112 = true :=
  pieceOK_join_map (start := 83067) (mid := 84622) (stop := 87845)
    (f := rowOf) (rs := r6_65) (ss := (r6_66 ++ r6_67))
    (a := (175595, 99359)) (b := (192129, 442588)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_65 hrows) (combine_6_62 hrows)

private theorem combine_6_64 (hrows : RowsOK) :
    pieceOK 89386 92650 weights (fun i => rawEntry i 6) (rowsOf (r6_69 ++ r6_70)) (791673, 346819) 1408 = true :=
  pieceOK_join_map (start := 89386) (mid := 90999) (stop := 92650)
    (f := rowOf) (rs := r6_69) (ss := r6_70)
    (a := (152891, 983499)) (b := (934210, 526858)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_69 hrows) (p_direct_check_6_70 hrows)

private theorem combine_6_65 (hrows : RowsOK) :
    pieceOK 87845 92650 weights (fun i => rawEntry i 6) (rowsOf (r6_68 ++ (r6_69 ++ r6_70))) (334406, 256099) 2112 = true :=
  pieceOK_join_map (start := 87845) (mid := 89386) (stop := 92650)
    (f := rowOf) (rs := r6_68) (ss := (r6_69 ++ r6_70))
    (a := (593471, 960153)) (b := (791673, 346819)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_68 hrows) (combine_6_64 hrows)

private theorem combine_6_66 (hrows : RowsOK) :
    pieceOK 83067 92650 weights (fun i => rawEntry i 6) (rowsOf ((r6_65 ++ (r6_66 ++ r6_67)) ++ (r6_68 ++ (r6_69 ++ r6_70)))) (350508, 393827) 4224 = true :=
  pieceOK_join_map (start := 83067) (mid := 87845) (stop := 92650)
    (f := rowOf) (rs := (r6_65 ++ (r6_66 ++ r6_67))) (ss := (r6_68 ++ (r6_69 ++ r6_70)))
    (a := (17258, 387138)) (b := (334406, 256099)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_63 hrows) (combine_6_65 hrows)

private theorem combine_6_67 (hrows : RowsOK) :
    pieceOK 73788 92650 weights (fun i => rawEntry i 6) (rowsOf (((r6_59 ++ (r6_60 ++ r6_61)) ++ (r6_62 ++ (r6_63 ++ r6_64))) ++ ((r6_65 ++ (r6_66 ++ r6_67)) ++ (r6_68 ++ (r6_69 ++ r6_70))))) (703119, 1623) 8448 = true :=
  pieceOK_join_map (start := 73788) (mid := 83067) (stop := 92650)
    (f := rowOf) (rs := ((r6_59 ++ (r6_60 ++ r6_61)) ++ (r6_62 ++ (r6_63 ++ r6_64)))) (ss := ((r6_65 ++ (r6_66 ++ r6_67)) ++ (r6_68 ++ (r6_69 ++ r6_70))))
    (a := (1041315, 214292)) (b := (350508, 393827)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_6_61 hrows) (combine_6_66 hrows)

private theorem combine_6_68 (hrows : RowsOK) :
    pieceOK 56023 92650 weights (fun i => rawEntry i 6) (rowsOf ((((r6_47 ++ (r6_48 ++ r6_49)) ++ (r6_50 ++ (r6_51 ++ r6_52))) ++ ((r6_53 ++ (r6_54 ++ r6_55)) ++ (r6_56 ++ (r6_57 ++ r6_58)))) ++ (((r6_59 ++ (r6_60 ++ r6_61)) ++ (r6_62 ++ (r6_63 ++ r6_64))) ++ ((r6_65 ++ (r6_66 ++ r6_67)) ++ (r6_68 ++ (r6_69 ++ r6_70)))))) (856561, 618192) 16896 = true :=
  pieceOK_join_map (start := 56023) (mid := 73788) (stop := 92650)
    (f := rowOf) (rs := (((r6_47 ++ (r6_48 ++ r6_49)) ++ (r6_50 ++ (r6_51 ++ r6_52))) ++ ((r6_53 ++ (r6_54 ++ r6_55)) ++ (r6_56 ++ (r6_57 ++ r6_58))))) (ss := (((r6_59 ++ (r6_60 ++ r6_61)) ++ (r6_62 ++ (r6_63 ++ r6_64))) ++ ((r6_65 ++ (r6_66 ++ r6_67)) ++ (r6_68 ++ (r6_69 ++ r6_70)))))
    (a := (502654, 770697)) (b := (703119, 1623)) (k := 8448) (l := 8448)
    (by decide) (by decide) (combine_6_56 hrows) (combine_6_67 hrows)

private theorem combine_6_69 (hrows : RowsOK) :
    pieceOK 94240 97610 weights (fun i => rawEntry i 6) (rowsOf (r6_72 ++ r6_73)) (613247, 451235) 1408 = true :=
  pieceOK_join_map (start := 94240) (mid := 95893) (stop := 97610)
    (f := rowOf) (rs := r6_72) (ss := r6_73)
    (a := (180956, 613133)) (b := (760227, 866606)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_72 hrows) (p_direct_check_6_73 hrows)

private theorem combine_6_70 (hrows : RowsOK) :
    pieceOK 92650 97610 weights (fun i => rawEntry i 6) (rowsOf (r6_71 ++ (r6_72 ++ r6_73))) (659158, 438260) 2112 = true :=
  pieceOK_join_map (start := 92650) (mid := 94240) (stop := 97610)
    (f := rowOf) (rs := r6_71) (ss := (r6_72 ++ r6_73))
    (a := (218537, 72830)) (b := (613247, 451235)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_71 hrows) (combine_6_69 hrows)

private theorem combine_6_71 (hrows : RowsOK) :
    pieceOK 99273 102682 weights (fun i => rawEntry i 6) (rowsOf (r6_75 ++ r6_76)) (408654, 389888) 1408 = true :=
  pieceOK_join_map (start := 99273) (mid := 101002) (stop := 102682)
    (f := rowOf) (rs := r6_75) (ss := r6_76)
    (a := (1008058, 614160)) (b := (613876, 388512)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_75 hrows) (p_direct_check_6_76 hrows)

private theorem combine_6_72 (hrows : RowsOK) :
    pieceOK 97610 102682 weights (fun i => rawEntry i 6) (rowsOf (r6_74 ++ (r6_75 ++ r6_76))) (299476, 265984) 2112 = true :=
  pieceOK_join_map (start := 97610) (mid := 99273) (stop := 102682)
    (f := rowOf) (rs := r6_74) (ss := (r6_75 ++ r6_76))
    (a := (175514, 249866)) (b := (408654, 389888)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_74 hrows) (combine_6_71 hrows)

private theorem combine_6_73 (hrows : RowsOK) :
    pieceOK 92650 102682 weights (fun i => rawEntry i 6) (rowsOf ((r6_71 ++ (r6_72 ++ r6_73)) ++ (r6_74 ++ (r6_75 ++ r6_76)))) (958210, 172064) 4224 = true :=
  pieceOK_join_map (start := 92650) (mid := 97610) (stop := 102682)
    (f := rowOf) (rs := (r6_71 ++ (r6_72 ++ r6_73))) (ss := (r6_74 ++ (r6_75 ++ r6_76)))
    (a := (659158, 438260)) (b := (299476, 265984)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_70 hrows) (combine_6_72 hrows)

private theorem combine_6_74 (hrows : RowsOK) :
    pieceOK 104395 107889 weights (fun i => rawEntry i 6) (rowsOf (r6_78 ++ r6_79)) (863605, 516425) 1408 = true :=
  pieceOK_join_map (start := 104395) (mid := 106127) (stop := 107889)
    (f := rowOf) (rs := r6_78) (ss := r6_79)
    (a := (58519, 347058)) (b := (903650, 158329)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_78 hrows) (p_direct_check_6_79 hrows)

private theorem combine_6_75 (hrows : RowsOK) :
    pieceOK 102682 107889 weights (fun i => rawEntry i 6) (rowsOf (r6_77 ++ (r6_78 ++ r6_79))) (559561, 661826) 2112 = true :=
  pieceOK_join_map (start := 102682) (mid := 104395) (stop := 107889)
    (f := rowOf) (rs := r6_77) (ss := (r6_78 ++ r6_79))
    (a := (369852, 580671)) (b := (863605, 516425)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_77 hrows) (combine_6_74 hrows)

private theorem combine_6_76 (hrows : RowsOK) :
    pieceOK 109673 113108 weights (fun i => rawEntry i 6) (rowsOf (r6_81 ++ r6_82)) (211522, 633260) 1408 = true :=
  pieceOK_join_map (start := 109673) (mid := 111339) (stop := 113108)
    (f := rowOf) (rs := r6_81) (ss := r6_82)
    (a := (375396, 758017)) (b := (426022, 440457)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_81 hrows) (p_direct_check_6_82 hrows)

private theorem combine_6_77 (hrows : RowsOK) :
    pieceOK 107889 113108 weights (fun i => rawEntry i 6) (rowsOf (r6_80 ++ (r6_81 ++ r6_82))) (481464, 720106) 2112 = true :=
  pieceOK_join_map (start := 107889) (mid := 109673) (stop := 113108)
    (f := rowOf) (rs := r6_80) (ss := (r6_81 ++ r6_82))
    (a := (287482, 227076)) (b := (211522, 633260)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_80 hrows) (combine_6_76 hrows)

private theorem combine_6_78 (hrows : RowsOK) :
    pieceOK 102682 113108 weights (fun i => rawEntry i 6) (rowsOf ((r6_77 ++ (r6_78 ++ r6_79)) ++ (r6_80 ++ (r6_81 ++ r6_82)))) (1036657, 60704) 4224 = true :=
  pieceOK_join_map (start := 102682) (mid := 107889) (stop := 113108)
    (f := rowOf) (rs := (r6_77 ++ (r6_78 ++ r6_79))) (ss := (r6_80 ++ (r6_81 ++ r6_82)))
    (a := (559561, 661826)) (b := (481464, 720106)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_75 hrows) (combine_6_77 hrows)

private theorem combine_6_79 (hrows : RowsOK) :
    pieceOK 92650 113108 weights (fun i => rawEntry i 6) (rowsOf (((r6_71 ++ (r6_72 ++ r6_73)) ++ (r6_74 ++ (r6_75 ++ r6_76))) ++ ((r6_77 ++ (r6_78 ++ r6_79)) ++ (r6_80 ++ (r6_81 ++ r6_82))))) (85619, 842752) 8448 = true :=
  pieceOK_join_map (start := 92650) (mid := 102682) (stop := 113108)
    (f := rowOf) (rs := ((r6_71 ++ (r6_72 ++ r6_73)) ++ (r6_74 ++ (r6_75 ++ r6_76)))) (ss := ((r6_77 ++ (r6_78 ++ r6_79)) ++ (r6_80 ++ (r6_81 ++ r6_82))))
    (a := (958210, 172064)) (b := (1036657, 60704)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_6_73 hrows) (combine_6_78 hrows)

private theorem combine_6_80 (hrows : RowsOK) :
    pieceOK 114818 118445 weights (fun i => rawEntry i 6) (rowsOf (r6_84 ++ r6_85)) (529033, 367020) 1408 = true :=
  pieceOK_join_map (start := 114818) (mid := 116590) (stop := 118445)
    (f := rowOf) (rs := r6_84) (ss := r6_85)
    (a := (671426, 639774)) (b := (142411, 947952)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_84 hrows) (p_direct_check_6_85 hrows)

private theorem combine_6_81 (hrows : RowsOK) :
    pieceOK 113108 118445 weights (fun i => rawEntry i 6) (rowsOf (r6_83 ++ (r6_84 ++ r6_85))) (749908, 12311) 2112 = true :=
  pieceOK_join_map (start := 113108) (mid := 114818) (stop := 118445)
    (f := rowOf) (rs := r6_83) (ss := (r6_84 ++ r6_85))
    (a := (222173, 371506)) (b := (529033, 367020)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_83 hrows) (combine_6_80 hrows)

private theorem combine_6_82 (hrows : RowsOK) :
    pieceOK 120219 123803 weights (fun i => rawEntry i 6) (rowsOf (r6_87 ++ r6_88)) (822289, 190297) 1408 = true :=
  pieceOK_join_map (start := 120219) (mid := 121998) (stop := 123803)
    (f := rowOf) (rs := r6_87) (ss := r6_88)
    (a := (133235, 399528)) (b := (951394, 458643)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_87 hrows) (p_direct_check_6_88 hrows)

private theorem combine_6_83 (hrows : RowsOK) :
    pieceOK 118445 123803 weights (fun i => rawEntry i 6) (rowsOf (r6_86 ++ (r6_87 ++ r6_88))) (684870, 685912) 2112 = true :=
  pieceOK_join_map (start := 118445) (mid := 120219) (stop := 123803)
    (f := rowOf) (rs := r6_86) (ss := (r6_87 ++ r6_88))
    (a := (458583, 793616)) (b := (822289, 190297)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_86 hrows) (combine_6_82 hrows)

private theorem combine_6_84 (hrows : RowsOK) :
    pieceOK 113108 123803 weights (fun i => rawEntry i 6) (rowsOf ((r6_83 ++ (r6_84 ++ r6_85)) ++ (r6_86 ++ (r6_87 ++ r6_88)))) (66066, 13835) 4224 = true :=
  pieceOK_join_map (start := 113108) (mid := 118445) (stop := 123803)
    (f := rowOf) (rs := (r6_83 ++ (r6_84 ++ r6_85))) (ss := (r6_86 ++ (r6_87 ++ r6_88)))
    (a := (749908, 12311)) (b := (684870, 685912)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_6_81 hrows) (combine_6_83 hrows)

private theorem combine_6_85 (hrows : RowsOK) :
    pieceOK 125718 129368 weights (fun i => rawEntry i 6) (rowsOf (r6_90 ++ r6_91)) (209293, 895800) 1408 = true :=
  pieceOK_join_map (start := 125718) (mid := 127556) (stop := 129368)
    (f := rowOf) (rs := r6_90) (ss := r6_91)
    (a := (780822, 1040219)) (b := (580507, 704113)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_6_90 hrows) (p_direct_check_6_91 hrows)

private theorem combine_6_86 (hrows : RowsOK) :
    pieceOK 123803 129368 weights (fun i => rawEntry i 6) (rowsOf (r6_89 ++ (r6_90 ++ r6_91))) (786120, 197073) 2112 = true :=
  pieceOK_join_map (start := 123803) (mid := 125718) (stop := 129368)
    (f := rowOf) (rs := r6_89) (ss := (r6_90 ++ r6_91))
    (a := (577349, 961516)) (b := (209293, 895800)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_6_89 hrows) (combine_6_85 hrows)

private theorem combine_6_87 (hrows : RowsOK) :
    pieceOK 131307 149155 weights (fun i => rawEntry i 6) (rowsOf (r6_93 ++ r6_94)) (973044, 651475) 897 = true :=
  pieceOK_join_map (start := 131307) (mid := 133171) (stop := 149155)
    (f := rowOf) (rs := r6_93) (ss := r6_94)
    (a := (616699, 33836)) (b := (503823, 546036)) (k := 704) (l := 193)
    (by decide) (by decide) (p_direct_check_6_93 hrows) (p_direct_check_6_94 hrows)

private theorem combine_6_88 (hrows : RowsOK) :
    pieceOK 129368 149155 weights (fun i => rawEntry i 6) (rowsOf (r6_92 ++ (r6_93 ++ r6_94))) (630107, 727086) 1601 = true :=
  pieceOK_join_map (start := 129368) (mid := 131307) (stop := 149155)
    (f := rowOf) (rs := r6_92) (ss := (r6_93 ++ r6_94))
    (a := (476591, 305241)) (b := (973044, 651475)) (k := 704) (l := 897)
    (by decide) (by decide) (p_direct_check_6_92 hrows) (combine_6_87 hrows)

private theorem combine_6_89 (hrows : RowsOK) :
    pieceOK 123803 149155 weights (fun i => rawEntry i 6) (rowsOf ((r6_89 ++ (r6_90 ++ r6_91)) ++ (r6_92 ++ (r6_93 ++ r6_94)))) (156563, 99767) 3713 = true :=
  pieceOK_join_map (start := 123803) (mid := 129368) (stop := 149155)
    (f := rowOf) (rs := (r6_89 ++ (r6_90 ++ r6_91))) (ss := (r6_92 ++ (r6_93 ++ r6_94)))
    (a := (786120, 197073)) (b := (630107, 727086)) (k := 2112) (l := 1601)
    (by decide) (by decide) (combine_6_86 hrows) (combine_6_88 hrows)

private theorem combine_6_90 (hrows : RowsOK) :
    pieceOK 113108 149155 weights (fun i => rawEntry i 6) (rowsOf (((r6_83 ++ (r6_84 ++ r6_85)) ++ (r6_86 ++ (r6_87 ++ r6_88))) ++ ((r6_89 ++ (r6_90 ++ r6_91)) ++ (r6_92 ++ (r6_93 ++ r6_94))))) (221569, 111022) 7937 = true :=
  pieceOK_join_map (start := 113108) (mid := 123803) (stop := 149155)
    (f := rowOf) (rs := ((r6_83 ++ (r6_84 ++ r6_85)) ++ (r6_86 ++ (r6_87 ++ r6_88)))) (ss := ((r6_89 ++ (r6_90 ++ r6_91)) ++ (r6_92 ++ (r6_93 ++ r6_94))))
    (a := (66066, 13835)) (b := (156563, 99767)) (k := 4224) (l := 3713)
    (by decide) (by decide) (combine_6_84 hrows) (combine_6_89 hrows)

private theorem combine_6_91 (hrows : RowsOK) :
    pieceOK 92650 149155 weights (fun i => rawEntry i 6) (rowsOf ((((r6_71 ++ (r6_72 ++ r6_73)) ++ (r6_74 ++ (r6_75 ++ r6_76))) ++ ((r6_77 ++ (r6_78 ++ r6_79)) ++ (r6_80 ++ (r6_81 ++ r6_82)))) ++ (((r6_83 ++ (r6_84 ++ r6_85)) ++ (r6_86 ++ (r6_87 ++ r6_88))) ++ ((r6_89 ++ (r6_90 ++ r6_91)) ++ (r6_92 ++ (r6_93 ++ r6_94)))))) (143346, 798127) 16385 = true :=
  pieceOK_join_map (start := 92650) (mid := 113108) (stop := 149155)
    (f := rowOf) (rs := (((r6_71 ++ (r6_72 ++ r6_73)) ++ (r6_74 ++ (r6_75 ++ r6_76))) ++ ((r6_77 ++ (r6_78 ++ r6_79)) ++ (r6_80 ++ (r6_81 ++ r6_82))))) (ss := (((r6_83 ++ (r6_84 ++ r6_85)) ++ (r6_86 ++ (r6_87 ++ r6_88))) ++ ((r6_89 ++ (r6_90 ++ r6_91)) ++ (r6_92 ++ (r6_93 ++ r6_94)))))
    (a := (85619, 842752)) (b := (221569, 111022)) (k := 8448) (l := 7937)
    (by decide) (by decide) (combine_6_79 hrows) (combine_6_90 hrows)

private theorem combine_6_92 (hrows : RowsOK) :
    pieceOK 56023 149155 weights (fun i => rawEntry i 6) (rowsOf (((((r6_47 ++ (r6_48 ++ r6_49)) ++ (r6_50 ++ (r6_51 ++ r6_52))) ++ ((r6_53 ++ (r6_54 ++ r6_55)) ++ (r6_56 ++ (r6_57 ++ r6_58)))) ++ (((r6_59 ++ (r6_60 ++ r6_61)) ++ (r6_62 ++ (r6_63 ++ r6_64))) ++ ((r6_65 ++ (r6_66 ++ r6_67)) ++ (r6_68 ++ (r6_69 ++ r6_70))))) ++ ((((r6_71 ++ (r6_72 ++ r6_73)) ++ (r6_74 ++ (r6_75 ++ r6_76))) ++ ((r6_77 ++ (r6_78 ++ r6_79)) ++ (r6_80 ++ (r6_81 ++ r6_82)))) ++ (((r6_83 ++ (r6_84 ++ r6_85)) ++ (r6_86 ++ (r6_87 ++ r6_88))) ++ ((r6_89 ++ (r6_90 ++ r6_91)) ++ (r6_92 ++ (r6_93 ++ r6_94))))))) (998915, 344719) 33281 = true :=
  pieceOK_join_map (start := 56023) (mid := 92650) (stop := 149155)
    (f := rowOf) (rs := ((((r6_47 ++ (r6_48 ++ r6_49)) ++ (r6_50 ++ (r6_51 ++ r6_52))) ++ ((r6_53 ++ (r6_54 ++ r6_55)) ++ (r6_56 ++ (r6_57 ++ r6_58)))) ++ (((r6_59 ++ (r6_60 ++ r6_61)) ++ (r6_62 ++ (r6_63 ++ r6_64))) ++ ((r6_65 ++ (r6_66 ++ r6_67)) ++ (r6_68 ++ (r6_69 ++ r6_70)))))) (ss := ((((r6_71 ++ (r6_72 ++ r6_73)) ++ (r6_74 ++ (r6_75 ++ r6_76))) ++ ((r6_77 ++ (r6_78 ++ r6_79)) ++ (r6_80 ++ (r6_81 ++ r6_82)))) ++ (((r6_83 ++ (r6_84 ++ r6_85)) ++ (r6_86 ++ (r6_87 ++ r6_88))) ++ ((r6_89 ++ (r6_90 ++ r6_91)) ++ (r6_92 ++ (r6_93 ++ r6_94))))))
    (a := (856561, 618192)) (b := (143346, 798127)) (k := 16896) (l := 16385)
    (by decide) (by decide) (combine_6_68 hrows) (combine_6_91 hrows)

private theorem combine_6_93 (hrows : RowsOK) :
    pieceOK 0 149155 weights (fun i => rawEntry i 6) (rowsOf ((((((r6_0 ++ r6_1) ++ (r6_2 ++ (r6_3 ++ r6_4))) ++ ((r6_5 ++ (r6_6 ++ r6_7)) ++ (r6_8 ++ (r6_9 ++ r6_10)))) ++ (((r6_11 ++ (r6_12 ++ r6_13)) ++ (r6_14 ++ (r6_15 ++ r6_16))) ++ ((r6_17 ++ (r6_18 ++ r6_19)) ++ (r6_20 ++ (r6_21 ++ r6_22))))) ++ ((((r6_23 ++ (r6_24 ++ r6_25)) ++ (r6_26 ++ (r6_27 ++ r6_28))) ++ ((r6_29 ++ (r6_30 ++ r6_31)) ++ (r6_32 ++ (r6_33 ++ r6_34)))) ++ (((r6_35 ++ (r6_36 ++ r6_37)) ++ (r6_38 ++ (r6_39 ++ r6_40))) ++ ((r6_41 ++ (r6_42 ++ r6_43)) ++ (r6_44 ++ (r6_45 ++ r6_46)))))) ++ (((((r6_47 ++ (r6_48 ++ r6_49)) ++ (r6_50 ++ (r6_51 ++ r6_52))) ++ ((r6_53 ++ (r6_54 ++ r6_55)) ++ (r6_56 ++ (r6_57 ++ r6_58)))) ++ (((r6_59 ++ (r6_60 ++ r6_61)) ++ (r6_62 ++ (r6_63 ++ r6_64))) ++ ((r6_65 ++ (r6_66 ++ r6_67)) ++ (r6_68 ++ (r6_69 ++ r6_70))))) ++ ((((r6_71 ++ (r6_72 ++ r6_73)) ++ (r6_74 ++ (r6_75 ++ r6_76))) ++ ((r6_77 ++ (r6_78 ++ r6_79)) ++ (r6_80 ++ (r6_81 ++ r6_82)))) ++ (((r6_83 ++ (r6_84 ++ r6_85)) ++ (r6_86 ++ (r6_87 ++ r6_88))) ++ ((r6_89 ++ (r6_90 ++ r6_91)) ++ (r6_92 ++ (r6_93 ++ r6_94)))))))) (0, 0) 66369 = true :=
  pieceOK_join_map (start := 0) (mid := 56023) (stop := 149155)
    (f := rowOf) (rs := (((((r6_0 ++ r6_1) ++ (r6_2 ++ (r6_3 ++ r6_4))) ++ ((r6_5 ++ (r6_6 ++ r6_7)) ++ (r6_8 ++ (r6_9 ++ r6_10)))) ++ (((r6_11 ++ (r6_12 ++ r6_13)) ++ (r6_14 ++ (r6_15 ++ r6_16))) ++ ((r6_17 ++ (r6_18 ++ r6_19)) ++ (r6_20 ++ (r6_21 ++ r6_22))))) ++ ((((r6_23 ++ (r6_24 ++ r6_25)) ++ (r6_26 ++ (r6_27 ++ r6_28))) ++ ((r6_29 ++ (r6_30 ++ r6_31)) ++ (r6_32 ++ (r6_33 ++ r6_34)))) ++ (((r6_35 ++ (r6_36 ++ r6_37)) ++ (r6_38 ++ (r6_39 ++ r6_40))) ++ ((r6_41 ++ (r6_42 ++ r6_43)) ++ (r6_44 ++ (r6_45 ++ r6_46))))))) (ss := (((((r6_47 ++ (r6_48 ++ r6_49)) ++ (r6_50 ++ (r6_51 ++ r6_52))) ++ ((r6_53 ++ (r6_54 ++ r6_55)) ++ (r6_56 ++ (r6_57 ++ r6_58)))) ++ (((r6_59 ++ (r6_60 ++ r6_61)) ++ (r6_62 ++ (r6_63 ++ r6_64))) ++ ((r6_65 ++ (r6_66 ++ r6_67)) ++ (r6_68 ++ (r6_69 ++ r6_70))))) ++ ((((r6_71 ++ (r6_72 ++ r6_73)) ++ (r6_74 ++ (r6_75 ++ r6_76))) ++ ((r6_77 ++ (r6_78 ++ r6_79)) ++ (r6_80 ++ (r6_81 ++ r6_82)))) ++ (((r6_83 ++ (r6_84 ++ r6_85)) ++ (r6_86 ++ (r6_87 ++ r6_88))) ++ ((r6_89 ++ (r6_90 ++ r6_91)) ++ (r6_92 ++ (r6_93 ++ r6_94)))))))
    (a := (998915, 687244)) (b := (998915, 344719)) (k := 33088) (l := 33281)
    (by decide) (by decide) (combine_6_45 hrows) (combine_6_92 hrows)

private theorem C6all_direct (hrows : RowsOK) :
    pieceOK 0 149155 weights (fun i => rawEntry i 6) (column 6) (0, 0) 66369 = true := by
  change pieceOK 0 149155 weights (fun i => rawEntry i 6) (rowsOf heavy6) (0, 0) 66369 = true
  exact combine_6_93 hrows

theorem C6_direct (hrows : RowsOK) : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 6 1 66369 := by
  have h := pieceOK_sound (C6all_direct hrows)
  constructor
  · simp only [FlatLead.scan, Bool.and_true, columnOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, h.2.1.trans (by decide +kernel : (0, 0) = wanted 6)⟩
  · simpa only [sumRange, Nat.add_zero] using h.2.2

theorem allCol006 (hrows : RowsOK) : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 6 1 66369 := (C6_direct hrows)

assert_axioms_only allCol006

end Elkies28.K28FourData
