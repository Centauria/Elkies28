import K28FourData.Columns
import K28FourData.Heavy13_00
import K28FourData.Heavy13_01
import K28FourData.Heavy13_02
import K28FourData.Heavy13_03
import K28FourData.Heavy13_04
import K28FourData.Heavy13_05
import K28FourData.Heavy13_06
import K28FourData.Heavy13_07
import K28FourData.Heavy13_08
import K28FourData.Heavy13_09
import K28FourData.Heavy13_10
import K28FourData.Heavy13_11
import K28Audit.AxiomCheck

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem p_direct_check_13_0 (hrows : RowsOK) :
    pieceOK 0 971 weights (fun i => rawEntry i 13) (rowsOf r13_0) (937032, 519296) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_0

private theorem p_direct_check_13_1 (hrows : RowsOK) :
    pieceOK 971 1936 weights (fun i => rawEntry i 13) (rowsOf r13_1) (818662, 207627) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_1

private theorem p_direct_check_13_2 (hrows : RowsOK) :
    pieceOK 1936 2925 weights (fun i => rawEntry i 13) (rowsOf r13_2) (166002, 608217) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_2

private theorem p_direct_check_13_3 (hrows : RowsOK) :
    pieceOK 2925 3907 weights (fun i => rawEntry i 13) (rowsOf r13_3) (605662, 591981) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_3

private theorem p_direct_check_13_4 (hrows : RowsOK) :
    pieceOK 3907 4929 weights (fun i => rawEntry i 13) (rowsOf r13_4) (647881, 587460) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_4

private theorem p_direct_check_13_5 (hrows : RowsOK) :
    pieceOK 4929 5952 weights (fun i => rawEntry i 13) (rowsOf r13_5) (285665, 565532) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_5

private theorem p_direct_check_13_6 (hrows : RowsOK) :
    pieceOK 5952 7004 weights (fun i => rawEntry i 13) (rowsOf r13_6) (666361, 803002) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_6

private theorem p_direct_check_13_7 (hrows : RowsOK) :
    pieceOK 7004 8017 weights (fun i => rawEntry i 13) (rowsOf r13_7) (778784, 745812) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_7

private theorem p_direct_check_13_8 (hrows : RowsOK) :
    pieceOK 8017 9090 weights (fun i => rawEntry i 13) (rowsOf r13_8) (759166, 49788) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_8

private theorem p_direct_check_13_9 (hrows : RowsOK) :
    pieceOK 9090 10176 weights (fun i => rawEntry i 13) (rowsOf r13_9) (785329, 116076) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_9

private theorem p_direct_check_13_10 (hrows : RowsOK) :
    pieceOK 10176 11261 weights (fun i => rawEntry i 13) (rowsOf r13_10) (804802, 674189) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_10

private theorem p_direct_check_13_11 (hrows : RowsOK) :
    pieceOK 11261 12334 weights (fun i => rawEntry i 13) (rowsOf r13_11) (315441, 311824) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_11

private theorem p_direct_check_13_12 (hrows : RowsOK) :
    pieceOK 12334 13399 weights (fun i => rawEntry i 13) (rowsOf r13_12) (727758, 190233) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_12

private theorem p_direct_check_13_13 (hrows : RowsOK) :
    pieceOK 13399 14464 weights (fun i => rawEntry i 13) (rowsOf r13_13) (473838, 833408) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_13

private theorem p_direct_check_13_14 (hrows : RowsOK) :
    pieceOK 14464 15574 weights (fun i => rawEntry i 13) (rowsOf r13_14) (470715, 815426) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_14

private theorem p_direct_check_13_15 (hrows : RowsOK) :
    pieceOK 15574 16698 weights (fun i => rawEntry i 13) (rowsOf r13_15) (596743, 452213) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_15

private theorem p_direct_check_13_16 (hrows : RowsOK) :
    pieceOK 16698 17843 weights (fun i => rawEntry i 13) (rowsOf r13_16) (247543, 151321) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_16

private theorem p_direct_check_13_17 (hrows : RowsOK) :
    pieceOK 17843 18990 weights (fun i => rawEntry i 13) (rowsOf r13_17) (689299, 234895) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_17

private theorem p_direct_check_13_18 (hrows : RowsOK) :
    pieceOK 18990 20166 weights (fun i => rawEntry i 13) (rowsOf r13_18) (427224, 691557) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_18

private theorem p_direct_check_13_19 (hrows : RowsOK) :
    pieceOK 20166 21312 weights (fun i => rawEntry i 13) (rowsOf r13_19) (818356, 948684) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_19

private theorem p_direct_check_13_20 (hrows : RowsOK) :
    pieceOK 21312 22508 weights (fun i => rawEntry i 13) (rowsOf r13_20) (670550, 306931) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_20

private theorem p_direct_check_13_21 (hrows : RowsOK) :
    pieceOK 22508 23689 weights (fun i => rawEntry i 13) (rowsOf r13_21) (927692, 299661) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_21

private theorem p_direct_check_13_22 (hrows : RowsOK) :
    pieceOK 23689 24877 weights (fun i => rawEntry i 13) (rowsOf r13_22) (479595, 440305) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_22

private theorem p_direct_check_13_23 (hrows : RowsOK) :
    pieceOK 24877 26039 weights (fun i => rawEntry i 13) (rowsOf r13_23) (750140, 1023639) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_23

private theorem p_direct_check_13_24 (hrows : RowsOK) :
    pieceOK 26039 27228 weights (fun i => rawEntry i 13) (rowsOf r13_24) (1025291, 82653) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_24

private theorem p_direct_check_13_25 (hrows : RowsOK) :
    pieceOK 27228 28458 weights (fun i => rawEntry i 13) (rowsOf r13_25) (16376, 364735) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_25

private theorem p_direct_check_13_26 (hrows : RowsOK) :
    pieceOK 28458 29637 weights (fun i => rawEntry i 13) (rowsOf r13_26) (633705, 408279) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_26

private theorem p_direct_check_13_27 (hrows : RowsOK) :
    pieceOK 29637 30894 weights (fun i => rawEntry i 13) (rowsOf r13_27) (40969, 132465) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_27

private theorem p_direct_check_13_28 (hrows : RowsOK) :
    pieceOK 30894 32174 weights (fun i => rawEntry i 13) (rowsOf r13_28) (106761, 1027620) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_28

private theorem p_direct_check_13_29 (hrows : RowsOK) :
    pieceOK 32174 33471 weights (fun i => rawEntry i 13) (rowsOf r13_29) (637320, 800506) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_29

private theorem p_direct_check_13_30 (hrows : RowsOK) :
    pieceOK 33471 34707 weights (fun i => rawEntry i 13) (rowsOf r13_30) (146430, 6306) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_30

private theorem p_direct_check_13_31 (hrows : RowsOK) :
    pieceOK 34707 35993 weights (fun i => rawEntry i 13) (rowsOf r13_31) (38583, 329406) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_31

private theorem p_direct_check_13_32 (hrows : RowsOK) :
    pieceOK 35993 37243 weights (fun i => rawEntry i 13) (rowsOf r13_32) (941418, 706757) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_32

private theorem p_direct_check_13_33 (hrows : RowsOK) :
    pieceOK 37243 38511 weights (fun i => rawEntry i 13) (rowsOf r13_33) (62655, 337595) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_33

private theorem p_direct_check_13_34 (hrows : RowsOK) :
    pieceOK 38511 39811 weights (fun i => rawEntry i 13) (rowsOf r13_34) (793358, 407525) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_34

private theorem p_direct_check_13_35 (hrows : RowsOK) :
    pieceOK 39811 41168 weights (fun i => rawEntry i 13) (rowsOf r13_35) (297787, 903111) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_35

private theorem p_direct_check_13_36 (hrows : RowsOK) :
    pieceOK 41168 42427 weights (fun i => rawEntry i 13) (rowsOf r13_36) (41764, 609194) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_36

private theorem p_direct_check_13_37 (hrows : RowsOK) :
    pieceOK 42427 43709 weights (fun i => rawEntry i 13) (rowsOf r13_37) (108767, 996800) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_37

private theorem p_direct_check_13_38 (hrows : RowsOK) :
    pieceOK 43709 45097 weights (fun i => rawEntry i 13) (rowsOf r13_38) (232030, 900263) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_38

private theorem p_direct_check_13_39 (hrows : RowsOK) :
    pieceOK 45097 46431 weights (fun i => rawEntry i 13) (rowsOf r13_39) (917646, 584605) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_39

private theorem p_direct_check_13_40 (hrows : RowsOK) :
    pieceOK 46431 47790 weights (fun i => rawEntry i 13) (rowsOf r13_40) (709124, 603509) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_40

private theorem p_direct_check_13_41 (hrows : RowsOK) :
    pieceOK 47790 49151 weights (fun i => rawEntry i 13) (rowsOf r13_41) (239194, 252453) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_41

private theorem p_direct_check_13_42 (hrows : RowsOK) :
    pieceOK 49151 50495 weights (fun i => rawEntry i 13) (rowsOf r13_42) (110295, 768956) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_42

private theorem p_direct_check_13_43 (hrows : RowsOK) :
    pieceOK 50495 51881 weights (fun i => rawEntry i 13) (rowsOf r13_43) (109635, 461536) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_43

private theorem p_direct_check_13_44 (hrows : RowsOK) :
    pieceOK 51881 53230 weights (fun i => rawEntry i 13) (rowsOf r13_44) (663566, 95967) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_44

private theorem p_direct_check_13_45 (hrows : RowsOK) :
    pieceOK 53230 54659 weights (fun i => rawEntry i 13) (rowsOf r13_45) (1001880, 343471) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_45

private theorem p_direct_check_13_46 (hrows : RowsOK) :
    pieceOK 54659 56023 weights (fun i => rawEntry i 13) (rowsOf r13_46) (803848, 488283) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_46

private theorem p_direct_check_13_47 (hrows : RowsOK) :
    pieceOK 56023 57473 weights (fun i => rawEntry i 13) (rowsOf r13_47) (488470, 433540) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_47

private theorem p_direct_check_13_48 (hrows : RowsOK) :
    pieceOK 57473 58920 weights (fun i => rawEntry i 13) (rowsOf r13_48) (523796, 147578) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_48

private theorem p_direct_check_13_49 (hrows : RowsOK) :
    pieceOK 58920 60350 weights (fun i => rawEntry i 13) (rowsOf r13_49) (320711, 94039) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_49

private theorem p_direct_check_13_50 (hrows : RowsOK) :
    pieceOK 60350 61779 weights (fun i => rawEntry i 13) (rowsOf r13_50) (551606, 356909) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_50

private theorem p_direct_check_13_51 (hrows : RowsOK) :
    pieceOK 61779 63248 weights (fun i => rawEntry i 13) (rowsOf r13_51) (378583, 477601) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_51

private theorem p_direct_check_13_52 (hrows : RowsOK) :
    pieceOK 63248 64710 weights (fun i => rawEntry i 13) (rowsOf r13_52) (546245, 485626) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_52

private theorem p_direct_check_13_53 (hrows : RowsOK) :
    pieceOK 64710 66222 weights (fun i => rawEntry i 13) (rowsOf r13_53) (777947, 919521) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_53

private theorem p_direct_check_13_54 (hrows : RowsOK) :
    pieceOK 66222 67690 weights (fun i => rawEntry i 13) (rowsOf r13_54) (899872, 1031033) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_54

private theorem p_direct_check_13_55 (hrows : RowsOK) :
    pieceOK 67690 69253 weights (fun i => rawEntry i 13) (rowsOf r13_55) (938880, 342577) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_55

private theorem p_direct_check_13_56 (hrows : RowsOK) :
    pieceOK 69253 70790 weights (fun i => rawEntry i 13) (rowsOf r13_56) (955057, 679342) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_56

private theorem p_direct_check_13_57 (hrows : RowsOK) :
    pieceOK 70790 72258 weights (fun i => rawEntry i 13) (rowsOf r13_57) (1023053, 551237) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_57

private theorem p_direct_check_13_58 (hrows : RowsOK) :
    pieceOK 72258 73788 weights (fun i => rawEntry i 13) (rowsOf r13_58) (817566, 67027) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_58

private theorem p_direct_check_13_59 (hrows : RowsOK) :
    pieceOK 73788 75352 weights (fun i => rawEntry i 13) (rowsOf r13_59) (552184, 221555) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_59

private theorem p_direct_check_13_60 (hrows : RowsOK) :
    pieceOK 75352 76848 weights (fun i => rawEntry i 13) (rowsOf r13_60) (10913, 640263) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_60

private theorem p_direct_check_13_61 (hrows : RowsOK) :
    pieceOK 76848 78355 weights (fun i => rawEntry i 13) (rowsOf r13_61) (114454, 649185) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_61

private theorem p_direct_check_13_62 (hrows : RowsOK) :
    pieceOK 78355 79931 weights (fun i => rawEntry i 13) (rowsOf r13_62) (703065, 342787) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_62

private theorem p_direct_check_13_63 (hrows : RowsOK) :
    pieceOK 79931 81429 weights (fun i => rawEntry i 13) (rowsOf r13_63) (170663, 795252) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_63

private theorem p_direct_check_13_64 (hrows : RowsOK) :
    pieceOK 81429 83067 weights (fun i => rawEntry i 13) (rowsOf r13_64) (119243, 167516) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_64

private theorem p_direct_check_13_65 (hrows : RowsOK) :
    pieceOK 83067 84622 weights (fun i => rawEntry i 13) (rowsOf r13_65) (79852, 933506) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_65

private theorem p_direct_check_13_66 (hrows : RowsOK) :
    pieceOK 84622 86249 weights (fun i => rawEntry i 13) (rowsOf r13_66) (1020133, 918503) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_66

private theorem p_direct_check_13_67 (hrows : RowsOK) :
    pieceOK 86249 87845 weights (fun i => rawEntry i 13) (rowsOf r13_67) (241521, 813835) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_67

private theorem p_direct_check_13_68 (hrows : RowsOK) :
    pieceOK 87845 89386 weights (fun i => rawEntry i 13) (rowsOf r13_68) (536971, 844295) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_68

private theorem p_direct_check_13_69 (hrows : RowsOK) :
    pieceOK 89386 90999 weights (fun i => rawEntry i 13) (rowsOf r13_69) (528527, 298380) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_69

private theorem p_direct_check_13_70 (hrows : RowsOK) :
    pieceOK 90999 92650 weights (fun i => rawEntry i 13) (rowsOf r13_70) (623000, 642423) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_70

private theorem p_direct_check_13_71 (hrows : RowsOK) :
    pieceOK 92650 94240 weights (fun i => rawEntry i 13) (rowsOf r13_71) (460222, 286090) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_71

private theorem p_direct_check_13_72 (hrows : RowsOK) :
    pieceOK 94240 95893 weights (fun i => rawEntry i 13) (rowsOf r13_72) (497237, 697985) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_72

private theorem p_direct_check_13_73 (hrows : RowsOK) :
    pieceOK 95893 97610 weights (fun i => rawEntry i 13) (rowsOf r13_73) (439558, 1036133) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_73

private theorem p_direct_check_13_74 (hrows : RowsOK) :
    pieceOK 97610 99273 weights (fun i => rawEntry i 13) (rowsOf r13_74) (930854, 947198) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_74

private theorem p_direct_check_13_75 (hrows : RowsOK) :
    pieceOK 99273 101002 weights (fun i => rawEntry i 13) (rowsOf r13_75) (966087, 197077) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_75

private theorem p_direct_check_13_76 (hrows : RowsOK) :
    pieceOK 101002 102682 weights (fun i => rawEntry i 13) (rowsOf r13_76) (761544, 320760) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_76

private theorem p_direct_check_13_77 (hrows : RowsOK) :
    pieceOK 102682 104395 weights (fun i => rawEntry i 13) (rowsOf r13_77) (751383, 954240) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_77

private theorem p_direct_check_13_78 (hrows : RowsOK) :
    pieceOK 104395 106127 weights (fun i => rawEntry i 13) (rowsOf r13_78) (361505, 1036660) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_78

private theorem p_direct_check_13_79 (hrows : RowsOK) :
    pieceOK 106127 107889 weights (fun i => rawEntry i 13) (rowsOf r13_79) (639716, 461136) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_79

private theorem p_direct_check_13_80 (hrows : RowsOK) :
    pieceOK 107889 109673 weights (fun i => rawEntry i 13) (rowsOf r13_80) (915787, 158261) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_80

private theorem p_direct_check_13_81 (hrows : RowsOK) :
    pieceOK 109673 111339 weights (fun i => rawEntry i 13) (rowsOf r13_81) (745050, 367112) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_81

private theorem p_direct_check_13_82 (hrows : RowsOK) :
    pieceOK 111339 113108 weights (fun i => rawEntry i 13) (rowsOf r13_82) (321514, 263969) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_82

private theorem p_direct_check_13_83 (hrows : RowsOK) :
    pieceOK 113108 114818 weights (fun i => rawEntry i 13) (rowsOf r13_83) (231292, 669869) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_83

private theorem p_direct_check_13_84 (hrows : RowsOK) :
    pieceOK 114818 116590 weights (fun i => rawEntry i 13) (rowsOf r13_84) (932737, 694407) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_84

private theorem p_direct_check_13_85 (hrows : RowsOK) :
    pieceOK 116590 118445 weights (fun i => rawEntry i 13) (rowsOf r13_85) (804244, 678128) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_85

private theorem p_direct_check_13_86 (hrows : RowsOK) :
    pieceOK 118445 120219 weights (fun i => rawEntry i 13) (rowsOf r13_86) (442067, 588096) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_86

private theorem p_direct_check_13_87 (hrows : RowsOK) :
    pieceOK 120219 121998 weights (fun i => rawEntry i 13) (rowsOf r13_87) (659794, 271097) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_87

private theorem p_direct_check_13_88 (hrows : RowsOK) :
    pieceOK 121998 123803 weights (fun i => rawEntry i 13) (rowsOf r13_88) (254900, 780980) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_88

private theorem p_direct_check_13_89 (hrows : RowsOK) :
    pieceOK 123803 125718 weights (fun i => rawEntry i 13) (rowsOf r13_89) (846145, 192933) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_89

private theorem p_direct_check_13_90 (hrows : RowsOK) :
    pieceOK 125718 127556 weights (fun i => rawEntry i 13) (rowsOf r13_90) (674422, 841753) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_90

private theorem p_direct_check_13_91 (hrows : RowsOK) :
    pieceOK 127556 129368 weights (fun i => rawEntry i 13) (rowsOf r13_91) (62084, 1033432) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_91

private theorem p_direct_check_13_92 (hrows : RowsOK) :
    pieceOK 129368 131307 weights (fun i => rawEntry i 13) (rowsOf r13_92) (490673, 163845) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_92

private theorem p_direct_check_13_93 (hrows : RowsOK) :
    pieceOK 131307 133171 weights (fun i => rawEntry i 13) (rowsOf r13_93) (697597, 979597) 704 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_93

private theorem p_direct_check_13_94 (hrows : RowsOK) :
    pieceOK 133171 149155 weights (fun i => rawEntry i 13) (rowsOf r13_94) (1004026, 170142) 192 = true :=
  directPieceWith_sound K28FastLiteral.rowCode_eq hrows (by decide) direct_check_13_94

private theorem combine_13_0 (hrows : RowsOK) :
    pieceOK 0 1936 weights (fun i => rawEntry i 13) (rowsOf (r13_0 ++ r13_1)) (143790, 560075) 1408 = true :=
  pieceOK_join_map (start := 0) (mid := 971) (stop := 1936)
    (f := rowOf) (rs := r13_0) (ss := r13_1)
    (a := (937032, 519296)) (b := (818662, 207627)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_0 hrows) (p_direct_check_13_1 hrows)

private theorem combine_13_1 (hrows : RowsOK) :
    pieceOK 2925 4929 weights (fun i => rawEntry i 13) (rowsOf (r13_3 ++ r13_4)) (57111, 581217) 1408 = true :=
  pieceOK_join_map (start := 2925) (mid := 3907) (stop := 4929)
    (f := rowOf) (rs := r13_3) (ss := r13_4)
    (a := (605662, 591981)) (b := (647881, 587460)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_3 hrows) (p_direct_check_13_4 hrows)

private theorem combine_13_2 (hrows : RowsOK) :
    pieceOK 1936 4929 weights (fun i => rawEntry i 13) (rowsOf (r13_2 ++ (r13_3 ++ r13_4))) (153445, 70058) 2112 = true :=
  pieceOK_join_map (start := 1936) (mid := 2925) (stop := 4929)
    (f := rowOf) (rs := r13_2) (ss := (r13_3 ++ r13_4))
    (a := (166002, 608217)) (b := (57111, 581217)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_2 hrows) (combine_13_1 hrows)

private theorem combine_13_3 (hrows : RowsOK) :
    pieceOK 0 4929 weights (fun i => rawEntry i 13) (rowsOf ((r13_0 ++ r13_1) ++ (r13_2 ++ (r13_3 ++ r13_4)))) (26315, 756549) 3520 = true :=
  pieceOK_join_map (start := 0) (mid := 1936) (stop := 4929)
    (f := rowOf) (rs := (r13_0 ++ r13_1)) (ss := (r13_2 ++ (r13_3 ++ r13_4)))
    (a := (143790, 560075)) (b := (153445, 70058)) (k := 1408) (l := 2112)
    (by decide) (by decide) (combine_13_0 hrows) (combine_13_2 hrows)

private theorem combine_13_4 (hrows : RowsOK) :
    pieceOK 5952 8017 weights (fun i => rawEntry i 13) (rowsOf (r13_6 ++ r13_7)) (116953, 852942) 1408 = true :=
  pieceOK_join_map (start := 5952) (mid := 7004) (stop := 8017)
    (f := rowOf) (rs := r13_6) (ss := r13_7)
    (a := (666361, 803002)) (b := (778784, 745812)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_6 hrows) (p_direct_check_13_7 hrows)

private theorem combine_13_5 (hrows : RowsOK) :
    pieceOK 4929 8017 weights (fun i => rawEntry i 13) (rowsOf (r13_5 ++ (r13_6 ++ r13_7))) (365368, 387603) 2112 = true :=
  pieceOK_join_map (start := 4929) (mid := 5952) (stop := 8017)
    (f := rowOf) (rs := r13_5) (ss := (r13_6 ++ r13_7))
    (a := (285665, 565532)) (b := (116953, 852942)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_5 hrows) (combine_13_4 hrows)

private theorem combine_13_6 (hrows : RowsOK) :
    pieceOK 9090 11261 weights (fun i => rawEntry i 13) (rowsOf (r13_9 ++ r13_10)) (506995, 249697) 1408 = true :=
  pieceOK_join_map (start := 9090) (mid := 10176) (stop := 11261)
    (f := rowOf) (rs := r13_9) (ss := r13_10)
    (a := (785329, 116076)) (b := (804802, 674189)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_9 hrows) (p_direct_check_13_10 hrows)

private theorem combine_13_7 (hrows : RowsOK) :
    pieceOK 8017 11261 weights (fun i => rawEntry i 13) (rowsOf (r13_8 ++ (r13_9 ++ r13_10))) (796941, 39279) 2112 = true :=
  pieceOK_join_map (start := 8017) (mid := 9090) (stop := 11261)
    (f := rowOf) (rs := r13_8) (ss := (r13_9 ++ r13_10))
    (a := (759166, 49788)) (b := (506995, 249697)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_8 hrows) (combine_13_6 hrows)

private theorem combine_13_8 (hrows : RowsOK) :
    pieceOK 4929 11261 weights (fun i => rawEntry i 13) (rowsOf ((r13_5 ++ (r13_6 ++ r13_7)) ++ (r13_8 ++ (r13_9 ++ r13_10)))) (637493, 94836) 4224 = true :=
  pieceOK_join_map (start := 4929) (mid := 8017) (stop := 11261)
    (f := rowOf) (rs := (r13_5 ++ (r13_6 ++ r13_7))) (ss := (r13_8 ++ (r13_9 ++ r13_10)))
    (a := (365368, 387603)) (b := (796941, 39279)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_5 hrows) (combine_13_7 hrows)

private theorem combine_13_9 (hrows : RowsOK) :
    pieceOK 0 11261 weights (fun i => rawEntry i 13) (rowsOf (((r13_0 ++ r13_1) ++ (r13_2 ++ (r13_3 ++ r13_4))) ++ ((r13_5 ++ (r13_6 ++ r13_7)) ++ (r13_8 ++ (r13_9 ++ r13_10))))) (646398, 711472) 7744 = true :=
  pieceOK_join_map (start := 0) (mid := 4929) (stop := 11261)
    (f := rowOf) (rs := ((r13_0 ++ r13_1) ++ (r13_2 ++ (r13_3 ++ r13_4)))) (ss := ((r13_5 ++ (r13_6 ++ r13_7)) ++ (r13_8 ++ (r13_9 ++ r13_10))))
    (a := (26315, 756549)) (b := (637493, 94836)) (k := 3520) (l := 4224)
    (by decide) (by decide) (combine_13_3 hrows) (combine_13_8 hrows)

private theorem combine_13_10 (hrows : RowsOK) :
    pieceOK 12334 14464 weights (fun i => rawEntry i 13) (rowsOf (r13_12 ++ r13_13)) (794656, 870999) 1408 = true :=
  pieceOK_join_map (start := 12334) (mid := 13399) (stop := 14464)
    (f := rowOf) (rs := r13_12) (ss := r13_13)
    (a := (727758, 190233)) (b := (473838, 833408)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_12 hrows) (p_direct_check_13_13 hrows)

private theorem combine_13_11 (hrows : RowsOK) :
    pieceOK 11261 14464 weights (fun i => rawEntry i 13) (rowsOf (r13_11 ++ (r13_12 ++ r13_13))) (585745, 886887) 2112 = true :=
  pieceOK_join_map (start := 11261) (mid := 12334) (stop := 14464)
    (f := rowOf) (rs := r13_11) (ss := (r13_12 ++ r13_13))
    (a := (315441, 311824)) (b := (794656, 870999)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_11 hrows) (combine_13_10 hrows)

private theorem combine_13_12 (hrows : RowsOK) :
    pieceOK 15574 17843 weights (fun i => rawEntry i 13) (rowsOf (r13_15 ++ r13_16)) (712176, 371563) 1408 = true :=
  pieceOK_join_map (start := 15574) (mid := 16698) (stop := 17843)
    (f := rowOf) (rs := r13_15) (ss := r13_16)
    (a := (596743, 452213)) (b := (247543, 151321)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_15 hrows) (p_direct_check_13_16 hrows)

private theorem combine_13_13 (hrows : RowsOK) :
    pieceOK 14464 17843 weights (fun i => rawEntry i 13) (rowsOf (r13_14 ++ (r13_15 ++ r13_16))) (914251, 775833) 2112 = true :=
  pieceOK_join_map (start := 14464) (mid := 15574) (stop := 17843)
    (f := rowOf) (rs := r13_14) (ss := (r13_15 ++ r13_16))
    (a := (470715, 815426)) (b := (712176, 371563)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_14 hrows) (combine_13_12 hrows)

private theorem combine_13_14 (hrows : RowsOK) :
    pieceOK 11261 17843 weights (fun i => rawEntry i 13) (rowsOf ((r13_11 ++ (r13_12 ++ r13_13)) ++ (r13_14 ++ (r13_15 ++ r13_16)))) (328538, 962303) 4224 = true :=
  pieceOK_join_map (start := 11261) (mid := 14464) (stop := 17843)
    (f := rowOf) (rs := (r13_11 ++ (r13_12 ++ r13_13))) (ss := (r13_14 ++ (r13_15 ++ r13_16)))
    (a := (585745, 886887)) (b := (914251, 775833)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_11 hrows) (combine_13_13 hrows)

private theorem combine_13_15 (hrows : RowsOK) :
    pieceOK 18990 21312 weights (fun i => rawEntry i 13) (rowsOf (r13_18 ++ r13_19)) (718956, 61497) 1408 = true :=
  pieceOK_join_map (start := 18990) (mid := 20166) (stop := 21312)
    (f := rowOf) (rs := r13_18) (ss := r13_19)
    (a := (427224, 691557)) (b := (818356, 948684)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_18 hrows) (p_direct_check_13_19 hrows)

private theorem combine_13_16 (hrows : RowsOK) :
    pieceOK 17843 21312 weights (fun i => rawEntry i 13) (rowsOf (r13_17 ++ (r13_18 ++ r13_19))) (31999, 648630) 2112 = true :=
  pieceOK_join_map (start := 17843) (mid := 18990) (stop := 21312)
    (f := rowOf) (rs := r13_17) (ss := (r13_18 ++ r13_19))
    (a := (689299, 234895)) (b := (718956, 61497)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_17 hrows) (combine_13_15 hrows)

private theorem combine_13_17 (hrows : RowsOK) :
    pieceOK 22508 24877 weights (fun i => rawEntry i 13) (rowsOf (r13_21 ++ r13_22)) (620199, 271412) 1408 = true :=
  pieceOK_join_map (start := 22508) (mid := 23689) (stop := 24877)
    (f := rowOf) (rs := r13_21) (ss := r13_22)
    (a := (927692, 299661)) (b := (479595, 440305)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_21 hrows) (p_direct_check_13_22 hrows)

private theorem combine_13_18 (hrows : RowsOK) :
    pieceOK 21312 24877 weights (fun i => rawEntry i 13) (rowsOf (r13_20 ++ (r13_21 ++ r13_22))) (216561, 571585) 2112 = true :=
  pieceOK_join_map (start := 21312) (mid := 22508) (stop := 24877)
    (f := rowOf) (rs := r13_20) (ss := (r13_21 ++ r13_22))
    (a := (670550, 306931)) (b := (620199, 271412)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_20 hrows) (combine_13_17 hrows)

private theorem combine_13_19 (hrows : RowsOK) :
    pieceOK 17843 24877 weights (fun i => rawEntry i 13) (rowsOf ((r13_17 ++ (r13_18 ++ r13_19)) ++ (r13_20 ++ (r13_21 ++ r13_22)))) (209166, 70022) 4224 = true :=
  pieceOK_join_map (start := 17843) (mid := 21312) (stop := 24877)
    (f := rowOf) (rs := (r13_17 ++ (r13_18 ++ r13_19))) (ss := (r13_20 ++ (r13_21 ++ r13_22)))
    (a := (31999, 648630)) (b := (216561, 571585)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_16 hrows) (combine_13_18 hrows)

private theorem combine_13_20 (hrows : RowsOK) :
    pieceOK 11261 24877 weights (fun i => rawEntry i 13) (rowsOf (((r13_11 ++ (r13_12 ++ r13_13)) ++ (r13_14 ++ (r13_15 ++ r13_16))) ++ ((r13_17 ++ (r13_18 ++ r13_19)) ++ (r13_20 ++ (r13_21 ++ r13_22))))) (406100, 966259) 8448 = true :=
  pieceOK_join_map (start := 11261) (mid := 17843) (stop := 24877)
    (f := rowOf) (rs := ((r13_11 ++ (r13_12 ++ r13_13)) ++ (r13_14 ++ (r13_15 ++ r13_16)))) (ss := ((r13_17 ++ (r13_18 ++ r13_19)) ++ (r13_20 ++ (r13_21 ++ r13_22))))
    (a := (328538, 962303)) (b := (209166, 70022)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_13_14 hrows) (combine_13_19 hrows)

private theorem combine_13_21 (hrows : RowsOK) :
    pieceOK 0 24877 weights (fun i => rawEntry i 13) (rowsOf ((((r13_0 ++ r13_1) ++ (r13_2 ++ (r13_3 ++ r13_4))) ++ ((r13_5 ++ (r13_6 ++ r13_7)) ++ (r13_8 ++ (r13_9 ++ r13_10)))) ++ (((r13_11 ++ (r13_12 ++ r13_13)) ++ (r13_14 ++ (r13_15 ++ r13_16))) ++ ((r13_17 ++ (r13_18 ++ r13_19)) ++ (r13_20 ++ (r13_21 ++ r13_22)))))) (1044138, 292119) 16192 = true :=
  pieceOK_join_map (start := 0) (mid := 11261) (stop := 24877)
    (f := rowOf) (rs := (((r13_0 ++ r13_1) ++ (r13_2 ++ (r13_3 ++ r13_4))) ++ ((r13_5 ++ (r13_6 ++ r13_7)) ++ (r13_8 ++ (r13_9 ++ r13_10))))) (ss := (((r13_11 ++ (r13_12 ++ r13_13)) ++ (r13_14 ++ (r13_15 ++ r13_16))) ++ ((r13_17 ++ (r13_18 ++ r13_19)) ++ (r13_20 ++ (r13_21 ++ r13_22)))))
    (a := (646398, 711472)) (b := (406100, 966259)) (k := 7744) (l := 8448)
    (by decide) (by decide) (combine_13_9 hrows) (combine_13_20 hrows)

private theorem combine_13_22 (hrows : RowsOK) :
    pieceOK 26039 28458 weights (fun i => rawEntry i 13) (rowsOf (r13_24 ++ r13_25)) (1022707, 325482) 1408 = true :=
  pieceOK_join_map (start := 26039) (mid := 27228) (stop := 28458)
    (f := rowOf) (rs := r13_24) (ss := r13_25)
    (a := (1025291, 82653)) (b := (16376, 364735)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_24 hrows) (p_direct_check_13_25 hrows)

private theorem combine_13_23 (hrows : RowsOK) :
    pieceOK 24877 28458 weights (fun i => rawEntry i 13) (rowsOf (r13_23 ++ (r13_24 ++ r13_25))) (321743, 31693) 2112 = true :=
  pieceOK_join_map (start := 24877) (mid := 26039) (stop := 28458)
    (f := rowOf) (rs := r13_23) (ss := (r13_24 ++ r13_25))
    (a := (750140, 1023639)) (b := (1022707, 325482)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_23 hrows) (combine_13_22 hrows)

private theorem combine_13_24 (hrows : RowsOK) :
    pieceOK 29637 32174 weights (fun i => rawEntry i 13) (rowsOf (r13_27 ++ r13_28)) (65792, 854876) 1408 = true :=
  pieceOK_join_map (start := 29637) (mid := 30894) (stop := 32174)
    (f := rowOf) (rs := r13_27) (ss := r13_28)
    (a := (40969, 132465)) (b := (106761, 1027620)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_27 hrows) (p_direct_check_13_28 hrows)

private theorem combine_13_25 (hrows : RowsOK) :
    pieceOK 28458 32174 weights (fun i => rawEntry i 13) (rowsOf (r13_26 ++ (r13_27 ++ r13_28))) (567913, 667787) 2112 = true :=
  pieceOK_join_map (start := 28458) (mid := 29637) (stop := 32174)
    (f := rowOf) (rs := r13_26) (ss := (r13_27 ++ r13_28))
    (a := (633705, 408279)) (b := (65792, 854876)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_26 hrows) (combine_13_24 hrows)

private theorem combine_13_26 (hrows : RowsOK) :
    pieceOK 24877 32174 weights (fun i => rawEntry i 13) (rowsOf ((r13_23 ++ (r13_24 ++ r13_25)) ++ (r13_26 ++ (r13_27 ++ r13_28)))) (803494, 713487) 4224 = true :=
  pieceOK_join_map (start := 24877) (mid := 28458) (stop := 32174)
    (f := rowOf) (rs := (r13_23 ++ (r13_24 ++ r13_25))) (ss := (r13_26 ++ (r13_27 ++ r13_28)))
    (a := (321743, 31693)) (b := (567913, 667787)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_23 hrows) (combine_13_25 hrows)

private theorem combine_13_27 (hrows : RowsOK) :
    pieceOK 33471 35993 weights (fun i => rawEntry i 13) (rowsOf (r13_30 ++ r13_31)) (175433, 330922) 1408 = true :=
  pieceOK_join_map (start := 33471) (mid := 34707) (stop := 35993)
    (f := rowOf) (rs := r13_30) (ss := r13_31)
    (a := (146430, 6306)) (b := (38583, 329406)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_30 hrows) (p_direct_check_13_31 hrows)

private theorem combine_13_28 (hrows : RowsOK) :
    pieceOK 32174 35993 weights (fun i => rawEntry i 13) (rowsOf (r13_29 ++ (r13_30 ++ r13_31))) (726209, 627544) 2112 = true :=
  pieceOK_join_map (start := 32174) (mid := 33471) (stop := 35993)
    (f := rowOf) (rs := r13_29) (ss := (r13_30 ++ r13_31))
    (a := (637320, 800506)) (b := (175433, 330922)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_29 hrows) (combine_13_27 hrows)

private theorem combine_13_29 (hrows : RowsOK) :
    pieceOK 37243 39811 weights (fun i => rawEntry i 13) (rowsOf (r13_33 ++ r13_34)) (847793, 196944) 1408 = true :=
  pieceOK_join_map (start := 37243) (mid := 38511) (stop := 39811)
    (f := rowOf) (rs := r13_33) (ss := r13_34)
    (a := (62655, 337595)) (b := (793358, 407525)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_33 hrows) (p_direct_check_13_34 hrows)

private theorem combine_13_30 (hrows : RowsOK) :
    pieceOK 35993 39811 weights (fun i => rawEntry i 13) (rowsOf (r13_32 ++ (r13_33 ++ r13_34))) (176859, 361653) 2112 = true :=
  pieceOK_join_map (start := 35993) (mid := 37243) (stop := 39811)
    (f := rowOf) (rs := r13_32) (ss := (r13_33 ++ r13_34))
    (a := (941418, 706757)) (b := (847793, 196944)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_32 hrows) (combine_13_29 hrows)

private theorem combine_13_31 (hrows : RowsOK) :
    pieceOK 32174 39811 weights (fun i => rawEntry i 13) (rowsOf ((r13_29 ++ (r13_30 ++ r13_31)) ++ (r13_32 ++ (r13_33 ++ r13_34)))) (632346, 919340) 4224 = true :=
  pieceOK_join_map (start := 32174) (mid := 35993) (stop := 39811)
    (f := rowOf) (rs := (r13_29 ++ (r13_30 ++ r13_31))) (ss := (r13_32 ++ (r13_33 ++ r13_34)))
    (a := (726209, 627544)) (b := (176859, 361653)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_28 hrows) (combine_13_30 hrows)

private theorem combine_13_32 (hrows : RowsOK) :
    pieceOK 24877 39811 weights (fun i => rawEntry i 13) (rowsOf (((r13_23 ++ (r13_24 ++ r13_25)) ++ (r13_26 ++ (r13_27 ++ r13_28))) ++ ((r13_29 ++ (r13_30 ++ r13_31)) ++ (r13_32 ++ (r13_33 ++ r13_34))))) (386236, 845345) 8448 = true :=
  pieceOK_join_map (start := 24877) (mid := 32174) (stop := 39811)
    (f := rowOf) (rs := ((r13_23 ++ (r13_24 ++ r13_25)) ++ (r13_26 ++ (r13_27 ++ r13_28)))) (ss := ((r13_29 ++ (r13_30 ++ r13_31)) ++ (r13_32 ++ (r13_33 ++ r13_34))))
    (a := (803494, 713487)) (b := (632346, 919340)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_13_26 hrows) (combine_13_31 hrows)

private theorem combine_13_33 (hrows : RowsOK) :
    pieceOK 41168 43709 weights (fun i => rawEntry i 13) (rowsOf (r13_36 ++ r13_37)) (68603, 450158) 1408 = true :=
  pieceOK_join_map (start := 41168) (mid := 42427) (stop := 43709)
    (f := rowOf) (rs := r13_36) (ss := r13_37)
    (a := (41764, 609194)) (b := (108767, 996800)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_36 hrows) (p_direct_check_13_37 hrows)

private theorem combine_13_34 (hrows : RowsOK) :
    pieceOK 39811 43709 weights (fun i => rawEntry i 13) (rowsOf (r13_35 ++ (r13_36 ++ r13_37))) (360640, 725650) 2112 = true :=
  pieceOK_join_map (start := 39811) (mid := 41168) (stop := 43709)
    (f := rowOf) (rs := r13_35) (ss := (r13_36 ++ r13_37))
    (a := (297787, 903111)) (b := (68603, 450158)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_35 hrows) (combine_13_33 hrows)

private theorem combine_13_35 (hrows : RowsOK) :
    pieceOK 45097 47790 weights (fun i => rawEntry i 13) (rowsOf (r13_39 ++ r13_40)) (316042, 777964) 1408 = true :=
  pieceOK_join_map (start := 45097) (mid := 46431) (stop := 47790)
    (f := rowOf) (rs := r13_39) (ss := r13_40)
    (a := (917646, 584605)) (b := (709124, 603509)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_39 hrows) (p_direct_check_13_40 hrows)

private theorem combine_13_36 (hrows : RowsOK) :
    pieceOK 43709 47790 weights (fun i => rawEntry i 13) (rowsOf (r13_38 ++ (r13_39 ++ r13_40))) (481492, 450625) 2112 = true :=
  pieceOK_join_map (start := 43709) (mid := 45097) (stop := 47790)
    (f := rowOf) (rs := r13_38) (ss := (r13_39 ++ r13_40))
    (a := (232030, 900263)) (b := (316042, 777964)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_38 hrows) (combine_13_35 hrows)

private theorem combine_13_37 (hrows : RowsOK) :
    pieceOK 39811 47790 weights (fun i => rawEntry i 13) (rowsOf ((r13_35 ++ (r13_36 ++ r13_37)) ++ (r13_38 ++ (r13_39 ++ r13_40)))) (186388, 586259) 4224 = true :=
  pieceOK_join_map (start := 39811) (mid := 43709) (stop := 47790)
    (f := rowOf) (rs := (r13_35 ++ (r13_36 ++ r13_37))) (ss := (r13_38 ++ (r13_39 ++ r13_40)))
    (a := (360640, 725650)) (b := (481492, 450625)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_34 hrows) (combine_13_36 hrows)

private theorem combine_13_38 (hrows : RowsOK) :
    pieceOK 49151 51881 weights (fun i => rawEntry i 13) (rowsOf (r13_42 ++ r13_43)) (660, 859423) 1408 = true :=
  pieceOK_join_map (start := 49151) (mid := 50495) (stop := 51881)
    (f := rowOf) (rs := r13_42) (ss := r13_43)
    (a := (110295, 768956)) (b := (109635, 461536)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_42 hrows) (p_direct_check_13_43 hrows)

private theorem combine_13_39 (hrows : RowsOK) :
    pieceOK 47790 51881 weights (fun i => rawEntry i 13) (rowsOf (r13_41 ++ (r13_42 ++ r13_43))) (238798, 967978) 2112 = true :=
  pieceOK_join_map (start := 47790) (mid := 49151) (stop := 51881)
    (f := rowOf) (rs := r13_41) (ss := (r13_42 ++ r13_43))
    (a := (239194, 252453)) (b := (660, 859423)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_41 hrows) (combine_13_38 hrows)

private theorem combine_13_40 (hrows : RowsOK) :
    pieceOK 53230 56023 weights (fun i => rawEntry i 13) (rowsOf (r13_45 ++ r13_46)) (200080, 921340) 1408 = true :=
  pieceOK_join_map (start := 53230) (mid := 54659) (stop := 56023)
    (f := rowOf) (rs := r13_45) (ss := r13_46)
    (a := (1001880, 343471)) (b := (803848, 488283)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_45 hrows) (p_direct_check_13_46 hrows)

private theorem combine_13_41 (hrows : RowsOK) :
    pieceOK 51881 56023 weights (fun i => rawEntry i 13) (rowsOf (r13_44 ++ (r13_45 ++ r13_46))) (601502, 882723) 2112 = true :=
  pieceOK_join_map (start := 51881) (mid := 53230) (stop := 56023)
    (f := rowOf) (rs := r13_44) (ss := (r13_45 ++ r13_46))
    (a := (663566, 95967)) (b := (200080, 921340)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_44 hrows) (combine_13_40 hrows)

private theorem combine_13_42 (hrows : RowsOK) :
    pieceOK 47790 56023 weights (fun i => rawEntry i 13) (rowsOf ((r13_41 ++ (r13_42 ++ r13_43)) ++ (r13_44 ++ (r13_45 ++ r13_46)))) (690512, 170375) 4224 = true :=
  pieceOK_join_map (start := 47790) (mid := 51881) (stop := 56023)
    (f := rowOf) (rs := (r13_41 ++ (r13_42 ++ r13_43))) (ss := (r13_44 ++ (r13_45 ++ r13_46)))
    (a := (238798, 967978)) (b := (601502, 882723)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_39 hrows) (combine_13_41 hrows)

private theorem combine_13_43 (hrows : RowsOK) :
    pieceOK 39811 56023 weights (fun i => rawEntry i 13) (rowsOf (((r13_35 ++ (r13_36 ++ r13_37)) ++ (r13_38 ++ (r13_39 ++ r13_40))) ++ ((r13_41 ++ (r13_42 ++ r13_43)) ++ (r13_44 ++ (r13_45 ++ r13_46))))) (545092, 582532) 8448 = true :=
  pieceOK_join_map (start := 39811) (mid := 47790) (stop := 56023)
    (f := rowOf) (rs := ((r13_35 ++ (r13_36 ++ r13_37)) ++ (r13_38 ++ (r13_39 ++ r13_40)))) (ss := ((r13_41 ++ (r13_42 ++ r13_43)) ++ (r13_44 ++ (r13_45 ++ r13_46))))
    (a := (186388, 586259)) (b := (690512, 170375)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_13_37 hrows) (combine_13_42 hrows)

private theorem combine_13_44 (hrows : RowsOK) :
    pieceOK 24877 56023 weights (fun i => rawEntry i 13) (rowsOf ((((r13_23 ++ (r13_24 ++ r13_25)) ++ (r13_26 ++ (r13_27 ++ r13_28))) ++ ((r13_29 ++ (r13_30 ++ r13_31)) ++ (r13_32 ++ (r13_33 ++ r13_34)))) ++ (((r13_35 ++ (r13_36 ++ r13_37)) ++ (r13_38 ++ (r13_39 ++ r13_40))) ++ ((r13_41 ++ (r13_42 ++ r13_43)) ++ (r13_44 ++ (r13_45 ++ r13_46)))))) (898552, 279969) 16896 = true :=
  pieceOK_join_map (start := 24877) (mid := 39811) (stop := 56023)
    (f := rowOf) (rs := (((r13_23 ++ (r13_24 ++ r13_25)) ++ (r13_26 ++ (r13_27 ++ r13_28))) ++ ((r13_29 ++ (r13_30 ++ r13_31)) ++ (r13_32 ++ (r13_33 ++ r13_34))))) (ss := (((r13_35 ++ (r13_36 ++ r13_37)) ++ (r13_38 ++ (r13_39 ++ r13_40))) ++ ((r13_41 ++ (r13_42 ++ r13_43)) ++ (r13_44 ++ (r13_45 ++ r13_46)))))
    (a := (386236, 845345)) (b := (545092, 582532)) (k := 8448) (l := 8448)
    (by decide) (by decide) (combine_13_32 hrows) (combine_13_43 hrows)

private theorem combine_13_45 (hrows : RowsOK) :
    pieceOK 0 56023 weights (fun i => rawEntry i 13) (rowsOf (((((r13_0 ++ r13_1) ++ (r13_2 ++ (r13_3 ++ r13_4))) ++ ((r13_5 ++ (r13_6 ++ r13_7)) ++ (r13_8 ++ (r13_9 ++ r13_10)))) ++ (((r13_11 ++ (r13_12 ++ r13_13)) ++ (r13_14 ++ (r13_15 ++ r13_16))) ++ ((r13_17 ++ (r13_18 ++ r13_19)) ++ (r13_20 ++ (r13_21 ++ r13_22))))) ++ ((((r13_23 ++ (r13_24 ++ r13_25)) ++ (r13_26 ++ (r13_27 ++ r13_28))) ++ ((r13_29 ++ (r13_30 ++ r13_31)) ++ (r13_32 ++ (r13_33 ++ r13_34)))) ++ (((r13_35 ++ (r13_36 ++ r13_37)) ++ (r13_38 ++ (r13_39 ++ r13_40))) ++ ((r13_41 ++ (r13_42 ++ r13_43)) ++ (r13_44 ++ (r13_45 ++ r13_46))))))) (154450, 889886) 33088 = true :=
  pieceOK_join_map (start := 0) (mid := 24877) (stop := 56023)
    (f := rowOf) (rs := ((((r13_0 ++ r13_1) ++ (r13_2 ++ (r13_3 ++ r13_4))) ++ ((r13_5 ++ (r13_6 ++ r13_7)) ++ (r13_8 ++ (r13_9 ++ r13_10)))) ++ (((r13_11 ++ (r13_12 ++ r13_13)) ++ (r13_14 ++ (r13_15 ++ r13_16))) ++ ((r13_17 ++ (r13_18 ++ r13_19)) ++ (r13_20 ++ (r13_21 ++ r13_22)))))) (ss := ((((r13_23 ++ (r13_24 ++ r13_25)) ++ (r13_26 ++ (r13_27 ++ r13_28))) ++ ((r13_29 ++ (r13_30 ++ r13_31)) ++ (r13_32 ++ (r13_33 ++ r13_34)))) ++ (((r13_35 ++ (r13_36 ++ r13_37)) ++ (r13_38 ++ (r13_39 ++ r13_40))) ++ ((r13_41 ++ (r13_42 ++ r13_43)) ++ (r13_44 ++ (r13_45 ++ r13_46))))))
    (a := (1044138, 292119)) (b := (898552, 279969)) (k := 16192) (l := 16896)
    (by decide) (by decide) (combine_13_21 hrows) (combine_13_44 hrows)

private theorem combine_13_46 (hrows : RowsOK) :
    pieceOK 57473 60350 weights (fun i => rawEntry i 13) (rowsOf (r13_48 ++ r13_49)) (203475, 510761) 1408 = true :=
  pieceOK_join_map (start := 57473) (mid := 58920) (stop := 60350)
    (f := rowOf) (rs := r13_48) (ss := r13_49)
    (a := (523796, 147578)) (b := (320711, 94039)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_48 hrows) (p_direct_check_13_49 hrows)

private theorem combine_13_47 (hrows : RowsOK) :
    pieceOK 56023 60350 weights (fun i => rawEntry i 13) (rowsOf (r13_47 ++ (r13_48 ++ r13_49))) (290501, 149183) 2112 = true :=
  pieceOK_join_map (start := 56023) (mid := 57473) (stop := 60350)
    (f := rowOf) (rs := r13_47) (ss := (r13_48 ++ r13_49))
    (a := (488470, 433540)) (b := (203475, 510761)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_47 hrows) (combine_13_46 hrows)

private theorem combine_13_48 (hrows : RowsOK) :
    pieceOK 61779 64710 weights (fun i => rawEntry i 13) (rowsOf (r13_51 ++ r13_52)) (889618, 26014) 1408 = true :=
  pieceOK_join_map (start := 61779) (mid := 63248) (stop := 64710)
    (f := rowOf) (rs := r13_51) (ss := r13_52)
    (a := (378583, 477601)) (b := (546245, 485626)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_51 hrows) (p_direct_check_13_52 hrows)

private theorem combine_13_49 (hrows : RowsOK) :
    pieceOK 60350 64710 weights (fun i => rawEntry i 13) (rowsOf (r13_50 ++ (r13_51 ++ r13_52))) (391588, 857505) 2112 = true :=
  pieceOK_join_map (start := 60350) (mid := 61779) (stop := 64710)
    (f := rowOf) (rs := r13_50) (ss := (r13_51 ++ r13_52))
    (a := (551606, 356909)) (b := (889618, 26014)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_50 hrows) (combine_13_48 hrows)

private theorem combine_13_50 (hrows : RowsOK) :
    pieceOK 56023 64710 weights (fun i => rawEntry i 13) (rowsOf ((r13_47 ++ (r13_48 ++ r13_49)) ++ (r13_50 ++ (r13_51 ++ r13_52)))) (104289, 736154) 4224 = true :=
  pieceOK_join_map (start := 56023) (mid := 60350) (stop := 64710)
    (f := rowOf) (rs := (r13_47 ++ (r13_48 ++ r13_49))) (ss := (r13_50 ++ (r13_51 ++ r13_52)))
    (a := (290501, 149183)) (b := (391588, 857505)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_47 hrows) (combine_13_49 hrows)

private theorem combine_13_51 (hrows : RowsOK) :
    pieceOK 66222 69253 weights (fun i => rawEntry i 13) (rowsOf (r13_54 ++ r13_55)) (256160, 430664) 1408 = true :=
  pieceOK_join_map (start := 66222) (mid := 67690) (stop := 69253)
    (f := rowOf) (rs := r13_54) (ss := r13_55)
    (a := (899872, 1031033)) (b := (938880, 342577)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_54 hrows) (p_direct_check_13_55 hrows)

private theorem combine_13_52 (hrows : RowsOK) :
    pieceOK 64710 69253 weights (fun i => rawEntry i 13) (rowsOf (r13_53 ++ (r13_54 ++ r13_55))) (538235, 744745) 2112 = true :=
  pieceOK_join_map (start := 64710) (mid := 66222) (stop := 69253)
    (f := rowOf) (rs := r13_53) (ss := (r13_54 ++ r13_55))
    (a := (777947, 919521)) (b := (256160, 430664)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_53 hrows) (combine_13_51 hrows)

private theorem combine_13_53 (hrows : RowsOK) :
    pieceOK 70790 73788 weights (fun i => rawEntry i 13) (rowsOf (r13_57 ++ r13_58)) (255443, 357530) 1408 = true :=
  pieceOK_join_map (start := 70790) (mid := 72258) (stop := 73788)
    (f := rowOf) (rs := r13_57) (ss := r13_58)
    (a := (1023053, 551237)) (b := (817566, 67027)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_57 hrows) (p_direct_check_13_58 hrows)

private theorem combine_13_54 (hrows : RowsOK) :
    pieceOK 69253 73788 weights (fun i => rawEntry i 13) (rowsOf (r13_56 ++ (r13_57 ++ r13_58))) (882530, 895397) 2112 = true :=
  pieceOK_join_map (start := 69253) (mid := 70790) (stop := 73788)
    (f := rowOf) (rs := r13_56) (ss := (r13_57 ++ r13_58))
    (a := (955057, 679342)) (b := (255443, 357530)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_56 hrows) (combine_13_53 hrows)

private theorem combine_13_55 (hrows : RowsOK) :
    pieceOK 64710 73788 weights (fun i => rawEntry i 13) (rowsOf ((r13_53 ++ (r13_54 ++ r13_55)) ++ (r13_56 ++ (r13_57 ++ r13_58)))) (344345, 967406) 4224 = true :=
  pieceOK_join_map (start := 64710) (mid := 69253) (stop := 73788)
    (f := rowOf) (rs := (r13_53 ++ (r13_54 ++ r13_55))) (ss := (r13_56 ++ (r13_57 ++ r13_58)))
    (a := (538235, 744745)) (b := (882530, 895397)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_52 hrows) (combine_13_54 hrows)

private theorem combine_13_56 (hrows : RowsOK) :
    pieceOK 56023 73788 weights (fun i => rawEntry i 13) (rowsOf (((r13_47 ++ (r13_48 ++ r13_49)) ++ (r13_50 ++ (r13_51 ++ r13_52))) ++ ((r13_53 ++ (r13_54 ++ r13_55)) ++ (r13_56 ++ (r13_57 ++ r13_58))))) (317048, 325749) 8448 = true :=
  pieceOK_join_map (start := 56023) (mid := 64710) (stop := 73788)
    (f := rowOf) (rs := ((r13_47 ++ (r13_48 ++ r13_49)) ++ (r13_50 ++ (r13_51 ++ r13_52)))) (ss := ((r13_53 ++ (r13_54 ++ r13_55)) ++ (r13_56 ++ (r13_57 ++ r13_58))))
    (a := (104289, 736154)) (b := (344345, 967406)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_13_50 hrows) (combine_13_55 hrows)

private theorem combine_13_57 (hrows : RowsOK) :
    pieceOK 75352 78355 weights (fun i => rawEntry i 13) (rowsOf (r13_60 ++ r13_61)) (103863, 2278) 1408 = true :=
  pieceOK_join_map (start := 75352) (mid := 76848) (stop := 78355)
    (f := rowOf) (rs := r13_60) (ss := r13_61)
    (a := (10913, 640263)) (b := (114454, 649185)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_60 hrows) (p_direct_check_13_61 hrows)

private theorem combine_13_58 (hrows : RowsOK) :
    pieceOK 73788 78355 weights (fun i => rawEntry i 13) (rowsOf (r13_59 ++ (r13_60 ++ r13_61))) (653647, 224549) 2112 = true :=
  pieceOK_join_map (start := 73788) (mid := 75352) (stop := 78355)
    (f := rowOf) (rs := r13_59) (ss := (r13_60 ++ r13_61))
    (a := (552184, 221555)) (b := (103863, 2278)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_59 hrows) (combine_13_57 hrows)

private theorem combine_13_59 (hrows : RowsOK) :
    pieceOK 79931 83067 weights (fun i => rawEntry i 13) (rowsOf (r13_63 ++ r13_64)) (215916, 933035) 1408 = true :=
  pieceOK_join_map (start := 79931) (mid := 81429) (stop := 83067)
    (f := rowOf) (rs := r13_63) (ss := r13_64)
    (a := (170663, 795252)) (b := (119243, 167516)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_63 hrows) (p_direct_check_13_64 hrows)

private theorem combine_13_60 (hrows : RowsOK) :
    pieceOK 78355 83067 weights (fun i => rawEntry i 13) (rowsOf (r13_62 ++ (r13_63 ++ r13_64))) (651573, 593376) 2112 = true :=
  pieceOK_join_map (start := 78355) (mid := 79931) (stop := 83067)
    (f := rowOf) (rs := r13_62) (ss := (r13_63 ++ r13_64))
    (a := (703065, 342787)) (b := (215916, 933035)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_62 hrows) (combine_13_59 hrows)

private theorem combine_13_61 (hrows : RowsOK) :
    pieceOK 73788 83067 weights (fun i => rawEntry i 13) (rowsOf ((r13_59 ++ (r13_60 ++ r13_61)) ++ (r13_62 ++ (r13_63 ++ r13_64)))) (2170, 233920) 4224 = true :=
  pieceOK_join_map (start := 73788) (mid := 78355) (stop := 83067)
    (f := rowOf) (rs := (r13_59 ++ (r13_60 ++ r13_61))) (ss := (r13_62 ++ (r13_63 ++ r13_64)))
    (a := (653647, 224549)) (b := (651573, 593376)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_58 hrows) (combine_13_60 hrows)

private theorem combine_13_62 (hrows : RowsOK) :
    pieceOK 84622 87845 weights (fun i => rawEntry i 13) (rowsOf (r13_66 ++ r13_67)) (802708, 125069) 1408 = true :=
  pieceOK_join_map (start := 84622) (mid := 86249) (stop := 87845)
    (f := rowOf) (rs := r13_66) (ss := r13_67)
    (a := (1020133, 918503)) (b := (241521, 813835)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_66 hrows) (p_direct_check_13_67 hrows)

private theorem combine_13_63 (hrows : RowsOK) :
    pieceOK 83067 87845 weights (fun i => rawEntry i 13) (rowsOf (r13_65 ++ (r13_66 ++ r13_67))) (854136, 1040779) 2112 = true :=
  pieceOK_join_map (start := 83067) (mid := 84622) (stop := 87845)
    (f := rowOf) (rs := r13_65) (ss := (r13_66 ++ r13_67))
    (a := (79852, 933506)) (b := (802708, 125069)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_65 hrows) (combine_13_62 hrows)

private theorem combine_13_64 (hrows : RowsOK) :
    pieceOK 89386 92650 weights (fun i => rawEntry i 13) (rowsOf (r13_69 ++ r13_70)) (102679, 344179) 1408 = true :=
  pieceOK_join_map (start := 89386) (mid := 90999) (stop := 92650)
    (f := rowOf) (rs := r13_69) (ss := r13_70)
    (a := (528527, 298380)) (b := (623000, 642423)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_69 hrows) (p_direct_check_13_70 hrows)

private theorem combine_13_65 (hrows : RowsOK) :
    pieceOK 87845 92650 weights (fun i => rawEntry i 13) (rowsOf (r13_68 ++ (r13_69 ++ r13_70))) (630940, 635767) 2112 = true :=
  pieceOK_join_map (start := 87845) (mid := 89386) (stop := 92650)
    (f := rowOf) (rs := r13_68) (ss := (r13_69 ++ r13_70))
    (a := (536971, 844295)) (b := (102679, 344179)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_68 hrows) (combine_13_64 hrows)

private theorem combine_13_66 (hrows : RowsOK) :
    pieceOK 83067 92650 weights (fun i => rawEntry i 13) (rowsOf ((r13_65 ++ (r13_66 ++ r13_67)) ++ (r13_68 ++ (r13_69 ++ r13_70)))) (305380, 1004260) 4224 = true :=
  pieceOK_join_map (start := 83067) (mid := 87845) (stop := 92650)
    (f := rowOf) (rs := (r13_65 ++ (r13_66 ++ r13_67))) (ss := (r13_68 ++ (r13_69 ++ r13_70)))
    (a := (854136, 1040779)) (b := (630940, 635767)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_63 hrows) (combine_13_65 hrows)

private theorem combine_13_67 (hrows : RowsOK) :
    pieceOK 73788 92650 weights (fun i => rawEntry i 13) (rowsOf (((r13_59 ++ (r13_60 ++ r13_61)) ++ (r13_62 ++ (r13_63 ++ r13_64))) ++ ((r13_65 ++ (r13_66 ++ r13_67)) ++ (r13_68 ++ (r13_69 ++ r13_70))))) (303262, 838468) 8448 = true :=
  pieceOK_join_map (start := 73788) (mid := 83067) (stop := 92650)
    (f := rowOf) (rs := ((r13_59 ++ (r13_60 ++ r13_61)) ++ (r13_62 ++ (r13_63 ++ r13_64)))) (ss := ((r13_65 ++ (r13_66 ++ r13_67)) ++ (r13_68 ++ (r13_69 ++ r13_70))))
    (a := (2170, 233920)) (b := (305380, 1004260)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_13_61 hrows) (combine_13_66 hrows)

private theorem combine_13_68 (hrows : RowsOK) :
    pieceOK 56023 92650 weights (fun i => rawEntry i 13) (rowsOf ((((r13_47 ++ (r13_48 ++ r13_49)) ++ (r13_50 ++ (r13_51 ++ r13_52))) ++ ((r13_53 ++ (r13_54 ++ r13_55)) ++ (r13_56 ++ (r13_57 ++ r13_58)))) ++ (((r13_59 ++ (r13_60 ++ r13_61)) ++ (r13_62 ++ (r13_63 ++ r13_64))) ++ ((r13_65 ++ (r13_66 ++ r13_67)) ++ (r13_68 ++ (r13_69 ++ r13_70)))))) (30438, 832297) 16896 = true :=
  pieceOK_join_map (start := 56023) (mid := 73788) (stop := 92650)
    (f := rowOf) (rs := (((r13_47 ++ (r13_48 ++ r13_49)) ++ (r13_50 ++ (r13_51 ++ r13_52))) ++ ((r13_53 ++ (r13_54 ++ r13_55)) ++ (r13_56 ++ (r13_57 ++ r13_58))))) (ss := (((r13_59 ++ (r13_60 ++ r13_61)) ++ (r13_62 ++ (r13_63 ++ r13_64))) ++ ((r13_65 ++ (r13_66 ++ r13_67)) ++ (r13_68 ++ (r13_69 ++ r13_70)))))
    (a := (317048, 325749)) (b := (303262, 838468)) (k := 8448) (l := 8448)
    (by decide) (by decide) (combine_13_56 hrows) (combine_13_67 hrows)

private theorem combine_13_69 (hrows : RowsOK) :
    pieceOK 94240 97610 weights (fun i => rawEntry i 13) (rowsOf (r13_72 ++ r13_73)) (74579, 261600) 1408 = true :=
  pieceOK_join_map (start := 94240) (mid := 95893) (stop := 97610)
    (f := rowOf) (rs := r13_72) (ss := r13_73)
    (a := (497237, 697985)) (b := (439558, 1036133)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_72 hrows) (p_direct_check_13_73 hrows)

private theorem combine_13_70 (hrows : RowsOK) :
    pieceOK 92650 97610 weights (fun i => rawEntry i 13) (rowsOf (r13_71 ++ (r13_72 ++ r13_73))) (403181, 434552) 2112 = true :=
  pieceOK_join_map (start := 92650) (mid := 94240) (stop := 97610)
    (f := rowOf) (rs := r13_71) (ss := (r13_72 ++ r13_73))
    (a := (460222, 286090)) (b := (74579, 261600)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_71 hrows) (combine_13_69 hrows)

private theorem combine_13_71 (hrows : RowsOK) :
    pieceOK 99273 102682 weights (fun i => rawEntry i 13) (rowsOf (r13_75 ++ r13_76)) (336655, 883181) 1408 = true :=
  pieceOK_join_map (start := 99273) (mid := 101002) (stop := 102682)
    (f := rowOf) (rs := r13_75) (ss := r13_76)
    (a := (966087, 197077)) (b := (761544, 320760)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_75 hrows) (p_direct_check_13_76 hrows)

private theorem combine_13_72 (hrows : RowsOK) :
    pieceOK 97610 102682 weights (fun i => rawEntry i 13) (rowsOf (r13_74 ++ (r13_75 ++ r13_76))) (726825, 469525) 2112 = true :=
  pieceOK_join_map (start := 97610) (mid := 99273) (stop := 102682)
    (f := rowOf) (rs := r13_74) (ss := (r13_75 ++ r13_76))
    (a := (930854, 947198)) (b := (336655, 883181)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_74 hrows) (combine_13_71 hrows)

private theorem combine_13_73 (hrows : RowsOK) :
    pieceOK 92650 102682 weights (fun i => rawEntry i 13) (rowsOf ((r13_71 ++ (r13_72 ++ r13_73)) ++ (r13_74 ++ (r13_75 ++ r13_76)))) (864708, 232772) 4224 = true :=
  pieceOK_join_map (start := 92650) (mid := 97610) (stop := 102682)
    (f := rowOf) (rs := (r13_71 ++ (r13_72 ++ r13_73))) (ss := (r13_74 ++ (r13_75 ++ r13_76)))
    (a := (403181, 434552)) (b := (726825, 469525)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_70 hrows) (combine_13_72 hrows)

private theorem combine_13_74 (hrows : RowsOK) :
    pieceOK 104395 107889 weights (fun i => rawEntry i 13) (rowsOf (r13_78 ++ r13_79)) (804549, 612356) 1408 = true :=
  pieceOK_join_map (start := 104395) (mid := 106127) (stop := 107889)
    (f := rowOf) (rs := r13_78) (ss := r13_79)
    (a := (361505, 1036660)) (b := (639716, 461136)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_78 hrows) (p_direct_check_13_79 hrows)

private theorem combine_13_75 (hrows : RowsOK) :
    pieceOK 102682 107889 weights (fun i => rawEntry i 13) (rowsOf (r13_77 ++ (r13_78 ++ r13_79))) (471506, 1020289) 2112 = true :=
  pieceOK_join_map (start := 102682) (mid := 104395) (stop := 107889)
    (f := rowOf) (rs := r13_77) (ss := (r13_78 ++ r13_79))
    (a := (751383, 954240)) (b := (804549, 612356)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_77 hrows) (combine_13_74 hrows)

private theorem combine_13_76 (hrows : RowsOK) :
    pieceOK 109673 113108 weights (fun i => rawEntry i 13) (rowsOf (r13_81 ++ r13_82)) (1030576, 121699) 1408 = true :=
  pieceOK_join_map (start := 109673) (mid := 111339) (stop := 113108)
    (f := rowOf) (rs := r13_81) (ss := r13_82)
    (a := (745050, 367112)) (b := (321514, 263969)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_81 hrows) (p_direct_check_13_82 hrows)

private theorem combine_13_77 (hrows : RowsOK) :
    pieceOK 107889 113108 weights (fun i => rawEntry i 13) (rowsOf (r13_80 ++ (r13_81 ++ r13_82))) (147707, 919638) 2112 = true :=
  pieceOK_join_map (start := 107889) (mid := 109673) (stop := 113108)
    (f := rowOf) (rs := r13_80) (ss := (r13_81 ++ r13_82))
    (a := (915787, 158261)) (b := (1030576, 121699)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_80 hrows) (combine_13_76 hrows)

private theorem combine_13_78 (hrows : RowsOK) :
    pieceOK 102682 113108 weights (fun i => rawEntry i 13) (rowsOf ((r13_77 ++ (r13_78 ++ r13_79)) ++ (r13_80 ++ (r13_81 ++ r13_82)))) (356649, 235781) 4224 = true :=
  pieceOK_join_map (start := 102682) (mid := 107889) (stop := 113108)
    (f := rowOf) (rs := (r13_77 ++ (r13_78 ++ r13_79))) (ss := (r13_80 ++ (r13_81 ++ r13_82)))
    (a := (471506, 1020289)) (b := (147707, 919638)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_75 hrows) (combine_13_77 hrows)

private theorem combine_13_79 (hrows : RowsOK) :
    pieceOK 92650 113108 weights (fun i => rawEntry i 13) (rowsOf (((r13_71 ++ (r13_72 ++ r13_73)) ++ (r13_74 ++ (r13_75 ++ r13_76))) ++ ((r13_77 ++ (r13_78 ++ r13_79)) ++ (r13_80 ++ (r13_81 ++ r13_82))))) (540909, 337217) 8448 = true :=
  pieceOK_join_map (start := 92650) (mid := 102682) (stop := 113108)
    (f := rowOf) (rs := ((r13_71 ++ (r13_72 ++ r13_73)) ++ (r13_74 ++ (r13_75 ++ r13_76)))) (ss := ((r13_77 ++ (r13_78 ++ r13_79)) ++ (r13_80 ++ (r13_81 ++ r13_82))))
    (a := (864708, 232772)) (b := (356649, 235781)) (k := 4224) (l := 4224)
    (by decide) (by decide) (combine_13_73 hrows) (combine_13_78 hrows)

private theorem combine_13_80 (hrows : RowsOK) :
    pieceOK 114818 118445 weights (fun i => rawEntry i 13) (rowsOf (r13_84 ++ r13_85)) (163349, 836087) 1408 = true :=
  pieceOK_join_map (start := 114818) (mid := 116590) (stop := 118445)
    (f := rowOf) (rs := r13_84) (ss := r13_85)
    (a := (932737, 694407)) (b := (804244, 678128)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_84 hrows) (p_direct_check_13_85 hrows)

private theorem combine_13_81 (hrows : RowsOK) :
    pieceOK 113108 118445 weights (fun i => rawEntry i 13) (rowsOf (r13_83 ++ (r13_84 ++ r13_85))) (129385, 327502) 2112 = true :=
  pieceOK_join_map (start := 113108) (mid := 114818) (stop := 118445)
    (f := rowOf) (rs := r13_83) (ss := (r13_84 ++ r13_85))
    (a := (231292, 669869)) (b := (163349, 836087)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_83 hrows) (combine_13_80 hrows)

private theorem combine_13_82 (hrows : RowsOK) :
    pieceOK 120219 123803 weights (fun i => rawEntry i 13) (rowsOf (r13_87 ++ r13_88)) (652006, 903517) 1408 = true :=
  pieceOK_join_map (start := 120219) (mid := 121998) (stop := 123803)
    (f := rowOf) (rs := r13_87) (ss := r13_88)
    (a := (659794, 271097)) (b := (254900, 780980)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_87 hrows) (p_direct_check_13_88 hrows)

private theorem combine_13_83 (hrows : RowsOK) :
    pieceOK 118445 123803 weights (fun i => rawEntry i 13) (rowsOf (r13_86 ++ (r13_87 ++ r13_88))) (1002549, 361183) 2112 = true :=
  pieceOK_join_map (start := 118445) (mid := 120219) (stop := 123803)
    (f := rowOf) (rs := r13_86) (ss := (r13_87 ++ r13_88))
    (a := (442067, 588096)) (b := (652006, 903517)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_86 hrows) (combine_13_82 hrows)

private theorem combine_13_84 (hrows : RowsOK) :
    pieceOK 113108 123803 weights (fun i => rawEntry i 13) (rowsOf ((r13_83 ++ (r13_84 ++ r13_85)) ++ (r13_86 ++ (r13_87 ++ r13_88)))) (963932, 13744) 4224 = true :=
  pieceOK_join_map (start := 113108) (mid := 118445) (stop := 123803)
    (f := rowOf) (rs := (r13_83 ++ (r13_84 ++ r13_85))) (ss := (r13_86 ++ (r13_87 ++ r13_88)))
    (a := (129385, 327502)) (b := (1002549, 361183)) (k := 2112) (l := 2112)
    (by decide) (by decide) (combine_13_81 hrows) (combine_13_83 hrows)

private theorem combine_13_85 (hrows : RowsOK) :
    pieceOK 125718 129368 weights (fun i => rawEntry i 13) (rowsOf (r13_90 ++ r13_91)) (702706, 220869) 1408 = true :=
  pieceOK_join_map (start := 125718) (mid := 127556) (stop := 129368)
    (f := rowOf) (rs := r13_90) (ss := r13_91)
    (a := (674422, 841753)) (b := (62084, 1033432)) (k := 704) (l := 704)
    (by decide) (by decide) (p_direct_check_13_90 hrows) (p_direct_check_13_91 hrows)

private theorem combine_13_86 (hrows : RowsOK) :
    pieceOK 123803 129368 weights (fun i => rawEntry i 13) (rowsOf (r13_89 ++ (r13_90 ++ r13_91))) (414131, 591648) 2112 = true :=
  pieceOK_join_map (start := 123803) (mid := 125718) (stop := 129368)
    (f := rowOf) (rs := r13_89) (ss := (r13_90 ++ r13_91))
    (a := (846145, 192933)) (b := (702706, 220869)) (k := 704) (l := 1408)
    (by decide) (by decide) (p_direct_check_13_89 hrows) (combine_13_85 hrows)

private theorem combine_13_87 (hrows : RowsOK) :
    pieceOK 131307 149155 weights (fun i => rawEntry i 13) (rowsOf (r13_93 ++ r13_94)) (390407, 420587) 896 = true :=
  pieceOK_join_map (start := 131307) (mid := 133171) (stop := 149155)
    (f := rowOf) (rs := r13_93) (ss := r13_94)
    (a := (697597, 979597)) (b := (1004026, 170142)) (k := 704) (l := 192)
    (by decide) (by decide) (p_direct_check_13_93 hrows) (p_direct_check_13_94 hrows)

private theorem combine_13_88 (hrows : RowsOK) :
    pieceOK 129368 149155 weights (fun i => rawEntry i 13) (rowsOf (r13_92 ++ (r13_93 ++ r13_94))) (166326, 106223) 1600 = true :=
  pieceOK_join_map (start := 129368) (mid := 131307) (stop := 149155)
    (f := rowOf) (rs := r13_92) (ss := (r13_93 ++ r13_94))
    (a := (490673, 163845)) (b := (390407, 420587)) (k := 704) (l := 896)
    (by decide) (by decide) (p_direct_check_13_92 hrows) (combine_13_87 hrows)

private theorem combine_13_89 (hrows : RowsOK) :
    pieceOK 123803 149155 weights (fun i => rawEntry i 13) (rowsOf ((r13_89 ++ (r13_90 ++ r13_91)) ++ (r13_92 ++ (r13_93 ++ r13_94)))) (317445, 694397) 3712 = true :=
  pieceOK_join_map (start := 123803) (mid := 129368) (stop := 149155)
    (f := rowOf) (rs := (r13_89 ++ (r13_90 ++ r13_91))) (ss := (r13_92 ++ (r13_93 ++ r13_94)))
    (a := (414131, 591648)) (b := (166326, 106223)) (k := 2112) (l := 1600)
    (by decide) (by decide) (combine_13_86 hrows) (combine_13_88 hrows)

private theorem combine_13_90 (hrows : RowsOK) :
    pieceOK 113108 149155 weights (fun i => rawEntry i 13) (rowsOf (((r13_83 ++ (r13_84 ++ r13_85)) ++ (r13_86 ++ (r13_87 ++ r13_88))) ++ ((r13_89 ++ (r13_90 ++ r13_91)) ++ (r13_92 ++ (r13_93 ++ r13_94))))) (683353, 933321) 7936 = true :=
  pieceOK_join_map (start := 113108) (mid := 123803) (stop := 149155)
    (f := rowOf) (rs := ((r13_83 ++ (r13_84 ++ r13_85)) ++ (r13_86 ++ (r13_87 ++ r13_88)))) (ss := ((r13_89 ++ (r13_90 ++ r13_91)) ++ (r13_92 ++ (r13_93 ++ r13_94))))
    (a := (963932, 13744)) (b := (317445, 694397)) (k := 4224) (l := 3712)
    (by decide) (by decide) (combine_13_84 hrows) (combine_13_89 hrows)

private theorem combine_13_91 (hrows : RowsOK) :
    pieceOK 92650 149155 weights (fun i => rawEntry i 13) (rowsOf ((((r13_71 ++ (r13_72 ++ r13_73)) ++ (r13_74 ++ (r13_75 ++ r13_76))) ++ ((r13_77 ++ (r13_78 ++ r13_79)) ++ (r13_80 ++ (r13_81 ++ r13_82)))) ++ (((r13_83 ++ (r13_84 ++ r13_85)) ++ (r13_86 ++ (r13_87 ++ r13_88))) ++ ((r13_89 ++ (r13_90 ++ r13_91)) ++ (r13_92 ++ (r13_93 ++ r13_94)))))) (142772, 219329) 16384 = true :=
  pieceOK_join_map (start := 92650) (mid := 113108) (stop := 149155)
    (f := rowOf) (rs := (((r13_71 ++ (r13_72 ++ r13_73)) ++ (r13_74 ++ (r13_75 ++ r13_76))) ++ ((r13_77 ++ (r13_78 ++ r13_79)) ++ (r13_80 ++ (r13_81 ++ r13_82))))) (ss := (((r13_83 ++ (r13_84 ++ r13_85)) ++ (r13_86 ++ (r13_87 ++ r13_88))) ++ ((r13_89 ++ (r13_90 ++ r13_91)) ++ (r13_92 ++ (r13_93 ++ r13_94)))))
    (a := (540909, 337217)) (b := (683353, 933321)) (k := 8448) (l := 7936)
    (by decide) (by decide) (combine_13_79 hrows) (combine_13_90 hrows)

private theorem combine_13_92 (hrows : RowsOK) :
    pieceOK 56023 149155 weights (fun i => rawEntry i 13) (rowsOf (((((r13_47 ++ (r13_48 ++ r13_49)) ++ (r13_50 ++ (r13_51 ++ r13_52))) ++ ((r13_53 ++ (r13_54 ++ r13_55)) ++ (r13_56 ++ (r13_57 ++ r13_58)))) ++ (((r13_59 ++ (r13_60 ++ r13_61)) ++ (r13_62 ++ (r13_63 ++ r13_64))) ++ ((r13_65 ++ (r13_66 ++ r13_67)) ++ (r13_68 ++ (r13_69 ++ r13_70))))) ++ ((((r13_71 ++ (r13_72 ++ r13_73)) ++ (r13_74 ++ (r13_75 ++ r13_76))) ++ ((r13_77 ++ (r13_78 ++ r13_79)) ++ (r13_80 ++ (r13_81 ++ r13_82)))) ++ (((r13_83 ++ (r13_84 ++ r13_85)) ++ (r13_86 ++ (r13_87 ++ r13_88))) ++ ((r13_89 ++ (r13_90 ++ r13_91)) ++ (r13_92 ++ (r13_93 ++ r13_94))))))) (154450, 1036108) 33280 = true :=
  pieceOK_join_map (start := 56023) (mid := 92650) (stop := 149155)
    (f := rowOf) (rs := ((((r13_47 ++ (r13_48 ++ r13_49)) ++ (r13_50 ++ (r13_51 ++ r13_52))) ++ ((r13_53 ++ (r13_54 ++ r13_55)) ++ (r13_56 ++ (r13_57 ++ r13_58)))) ++ (((r13_59 ++ (r13_60 ++ r13_61)) ++ (r13_62 ++ (r13_63 ++ r13_64))) ++ ((r13_65 ++ (r13_66 ++ r13_67)) ++ (r13_68 ++ (r13_69 ++ r13_70)))))) (ss := ((((r13_71 ++ (r13_72 ++ r13_73)) ++ (r13_74 ++ (r13_75 ++ r13_76))) ++ ((r13_77 ++ (r13_78 ++ r13_79)) ++ (r13_80 ++ (r13_81 ++ r13_82)))) ++ (((r13_83 ++ (r13_84 ++ r13_85)) ++ (r13_86 ++ (r13_87 ++ r13_88))) ++ ((r13_89 ++ (r13_90 ++ r13_91)) ++ (r13_92 ++ (r13_93 ++ r13_94))))))
    (a := (30438, 832297)) (b := (142772, 219329)) (k := 16896) (l := 16384)
    (by decide) (by decide) (combine_13_68 hrows) (combine_13_91 hrows)

private theorem combine_13_93 (hrows : RowsOK) :
    pieceOK 0 149155 weights (fun i => rawEntry i 13) (rowsOf ((((((r13_0 ++ r13_1) ++ (r13_2 ++ (r13_3 ++ r13_4))) ++ ((r13_5 ++ (r13_6 ++ r13_7)) ++ (r13_8 ++ (r13_9 ++ r13_10)))) ++ (((r13_11 ++ (r13_12 ++ r13_13)) ++ (r13_14 ++ (r13_15 ++ r13_16))) ++ ((r13_17 ++ (r13_18 ++ r13_19)) ++ (r13_20 ++ (r13_21 ++ r13_22))))) ++ ((((r13_23 ++ (r13_24 ++ r13_25)) ++ (r13_26 ++ (r13_27 ++ r13_28))) ++ ((r13_29 ++ (r13_30 ++ r13_31)) ++ (r13_32 ++ (r13_33 ++ r13_34)))) ++ (((r13_35 ++ (r13_36 ++ r13_37)) ++ (r13_38 ++ (r13_39 ++ r13_40))) ++ ((r13_41 ++ (r13_42 ++ r13_43)) ++ (r13_44 ++ (r13_45 ++ r13_46)))))) ++ (((((r13_47 ++ (r13_48 ++ r13_49)) ++ (r13_50 ++ (r13_51 ++ r13_52))) ++ ((r13_53 ++ (r13_54 ++ r13_55)) ++ (r13_56 ++ (r13_57 ++ r13_58)))) ++ (((r13_59 ++ (r13_60 ++ r13_61)) ++ (r13_62 ++ (r13_63 ++ r13_64))) ++ ((r13_65 ++ (r13_66 ++ r13_67)) ++ (r13_68 ++ (r13_69 ++ r13_70))))) ++ ((((r13_71 ++ (r13_72 ++ r13_73)) ++ (r13_74 ++ (r13_75 ++ r13_76))) ++ ((r13_77 ++ (r13_78 ++ r13_79)) ++ (r13_80 ++ (r13_81 ++ r13_82)))) ++ (((r13_83 ++ (r13_84 ++ r13_85)) ++ (r13_86 ++ (r13_87 ++ r13_88))) ++ ((r13_89 ++ (r13_90 ++ r13_91)) ++ (r13_92 ++ (r13_93 ++ r13_94)))))))) (0, 0) 66368 = true :=
  pieceOK_join_map (start := 0) (mid := 56023) (stop := 149155)
    (f := rowOf) (rs := (((((r13_0 ++ r13_1) ++ (r13_2 ++ (r13_3 ++ r13_4))) ++ ((r13_5 ++ (r13_6 ++ r13_7)) ++ (r13_8 ++ (r13_9 ++ r13_10)))) ++ (((r13_11 ++ (r13_12 ++ r13_13)) ++ (r13_14 ++ (r13_15 ++ r13_16))) ++ ((r13_17 ++ (r13_18 ++ r13_19)) ++ (r13_20 ++ (r13_21 ++ r13_22))))) ++ ((((r13_23 ++ (r13_24 ++ r13_25)) ++ (r13_26 ++ (r13_27 ++ r13_28))) ++ ((r13_29 ++ (r13_30 ++ r13_31)) ++ (r13_32 ++ (r13_33 ++ r13_34)))) ++ (((r13_35 ++ (r13_36 ++ r13_37)) ++ (r13_38 ++ (r13_39 ++ r13_40))) ++ ((r13_41 ++ (r13_42 ++ r13_43)) ++ (r13_44 ++ (r13_45 ++ r13_46))))))) (ss := (((((r13_47 ++ (r13_48 ++ r13_49)) ++ (r13_50 ++ (r13_51 ++ r13_52))) ++ ((r13_53 ++ (r13_54 ++ r13_55)) ++ (r13_56 ++ (r13_57 ++ r13_58)))) ++ (((r13_59 ++ (r13_60 ++ r13_61)) ++ (r13_62 ++ (r13_63 ++ r13_64))) ++ ((r13_65 ++ (r13_66 ++ r13_67)) ++ (r13_68 ++ (r13_69 ++ r13_70))))) ++ ((((r13_71 ++ (r13_72 ++ r13_73)) ++ (r13_74 ++ (r13_75 ++ r13_76))) ++ ((r13_77 ++ (r13_78 ++ r13_79)) ++ (r13_80 ++ (r13_81 ++ r13_82)))) ++ (((r13_83 ++ (r13_84 ++ r13_85)) ++ (r13_86 ++ (r13_87 ++ r13_88))) ++ ((r13_89 ++ (r13_90 ++ r13_91)) ++ (r13_92 ++ (r13_93 ++ r13_94)))))))
    (a := (154450, 889886)) (b := (154450, 1036108)) (k := 33088) (l := 33280)
    (by decide) (by decide) (combine_13_45 hrows) (combine_13_92 hrows)

private theorem C13all_direct (hrows : RowsOK) :
    pieceOK 0 149155 weights (fun i => rawEntry i 13) (column 13) (0, 0) 66368 = true := by
  change pieceOK 0 149155 weights (fun i => rawEntry i 13) (rowsOf heavy13) (0, 0) 66368 = true
  exact combine_13_93 hrows

theorem C13_direct (hrows : RowsOK) : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 13 1 66368 := by
  have h := pieceOK_sound (C13all_direct hrows)
  constructor
  · simp only [FlatLead.scan, Bool.and_true, columnOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, h.2.1.trans (by decide +kernel : (0, 0) = wanted 13)⟩
  · simpa only [sumRange, Nat.add_zero] using h.2.2

theorem allCol013 (hrows : RowsOK) : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 13 1 66368 := (C13_direct hrows)

#print axioms allCol013
#print sig allCol013

assert_axioms_only allCol013

end Elkies28.K28FourData
