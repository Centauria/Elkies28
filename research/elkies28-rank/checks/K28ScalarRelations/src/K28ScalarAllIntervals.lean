import ScalarGroups.G00
import ScalarGroups.G01
import ScalarGroups.G02
import ScalarGroups.G03
import ScalarGroups.G04
import ScalarGroups.G05
import ScalarGroups.G06
import ScalarGroups.G07
import ScalarGroups.G08
import ScalarGroups.G09
import ScalarGroups.G10
import ScalarGroups.G11
import ScalarGroups.G12
import ScalarGroups.G13
import ScalarGroups.G14
import ScalarGroups.G15

set_option maxRecDepth 4000000
set_option maxHeartbeats 40000000

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization

/-- Every actual scalar CSR relation row, with the complete 15,515-row index interval
built from independently compiled 100-row interval producers. -/
theorem ordinaryPi_A_allScalarRows (i : Fin 149155) (hi : 133640 ≤ i.val) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 141440
  case pos =>
    by_cases h : i.val < 137540
    case pos =>
      by_cases h : i.val < 135540
      case pos =>
        by_cases h : i.val < 134540
        case pos =>
          by_cases h : i.val < 134040
          case pos =>
            by_cases h : i.val < 133840
            case pos =>
              by_cases h : i.val < 133740
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I000 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I001 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 133940
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I002 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I003 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 134240
            case pos =>
              by_cases h : i.val < 134140
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I004 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I005 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 134340
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I006 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 134440
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I007 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I008 i (by omega) (by omega)
        case neg =>
          by_cases h : i.val < 135040
          case pos =>
            by_cases h : i.val < 134740
            case pos =>
              by_cases h : i.val < 134640
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I009 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I010 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 134840
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I011 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 134940
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I012 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I013 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 135240
            case pos =>
              by_cases h : i.val < 135140
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I014 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I015 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 135340
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I016 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 135440
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I017 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I018 i (by omega) (by omega)
      case neg =>
        by_cases h : i.val < 136540
        case pos =>
          by_cases h : i.val < 136040
          case pos =>
            by_cases h : i.val < 135740
            case pos =>
              by_cases h : i.val < 135640
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I019 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I020 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 135840
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I021 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 135940
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I022 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I023 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 136240
            case pos =>
              by_cases h : i.val < 136140
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I024 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I025 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 136340
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I026 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 136440
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I027 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I028 i (by omega) (by omega)
        case neg =>
          by_cases h : i.val < 137040
          case pos =>
            by_cases h : i.val < 136740
            case pos =>
              by_cases h : i.val < 136640
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I029 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I030 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 136840
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I031 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 136940
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I032 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I033 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 137240
            case pos =>
              by_cases h : i.val < 137140
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I034 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I035 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 137340
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I036 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 137440
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I037 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I038 i (by omega) (by omega)
    case neg =>
      by_cases h : i.val < 139440
      case pos =>
        by_cases h : i.val < 138440
        case pos =>
          by_cases h : i.val < 137940
          case pos =>
            by_cases h : i.val < 137740
            case pos =>
              by_cases h : i.val < 137640
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I039 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I040 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 137840
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I041 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I042 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 138140
            case pos =>
              by_cases h : i.val < 138040
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I043 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I044 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 138240
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I045 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 138340
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I046 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I047 i (by omega) (by omega)
        case neg =>
          by_cases h : i.val < 138940
          case pos =>
            by_cases h : i.val < 138640
            case pos =>
              by_cases h : i.val < 138540
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I048 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I049 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 138740
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I050 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 138840
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I051 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I052 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 139140
            case pos =>
              by_cases h : i.val < 139040
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I053 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I054 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 139240
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I055 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 139340
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I056 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I057 i (by omega) (by omega)
      case neg =>
        by_cases h : i.val < 140440
        case pos =>
          by_cases h : i.val < 139940
          case pos =>
            by_cases h : i.val < 139640
            case pos =>
              by_cases h : i.val < 139540
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I058 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I059 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 139740
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I060 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 139840
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I061 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I062 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 140140
            case pos =>
              by_cases h : i.val < 140040
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I063 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I064 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 140240
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I065 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 140340
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I066 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I067 i (by omega) (by omega)
        case neg =>
          by_cases h : i.val < 140940
          case pos =>
            by_cases h : i.val < 140640
            case pos =>
              by_cases h : i.val < 140540
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I068 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I069 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 140740
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I070 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 140840
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I071 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I072 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 141140
            case pos =>
              by_cases h : i.val < 141040
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I073 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I074 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 141240
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I075 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 141340
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I076 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I077 i (by omega) (by omega)
  case neg =>
    by_cases h : i.val < 145340
    case pos =>
      by_cases h : i.val < 143340
      case pos =>
        by_cases h : i.val < 142340
        case pos =>
          by_cases h : i.val < 141840
          case pos =>
            by_cases h : i.val < 141640
            case pos =>
              by_cases h : i.val < 141540
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I078 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I079 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 141740
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I080 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I081 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 142040
            case pos =>
              by_cases h : i.val < 141940
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I082 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I083 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 142140
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I084 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 142240
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I085 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I086 i (by omega) (by omega)
        case neg =>
          by_cases h : i.val < 142840
          case pos =>
            by_cases h : i.val < 142540
            case pos =>
              by_cases h : i.val < 142440
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I087 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I088 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 142640
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I089 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 142740
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I090 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I091 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 143040
            case pos =>
              by_cases h : i.val < 142940
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I092 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I093 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 143140
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I094 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 143240
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I095 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I096 i (by omega) (by omega)
      case neg =>
        by_cases h : i.val < 144340
        case pos =>
          by_cases h : i.val < 143840
          case pos =>
            by_cases h : i.val < 143540
            case pos =>
              by_cases h : i.val < 143440
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I097 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I098 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 143640
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I099 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 143740
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I100 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I101 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 144040
            case pos =>
              by_cases h : i.val < 143940
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I102 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I103 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 144140
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I104 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 144240
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I105 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I106 i (by omega) (by omega)
        case neg =>
          by_cases h : i.val < 144840
          case pos =>
            by_cases h : i.val < 144540
            case pos =>
              by_cases h : i.val < 144440
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I107 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I108 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 144640
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I109 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 144740
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I110 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I111 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 145040
            case pos =>
              by_cases h : i.val < 144940
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I112 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I113 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 145140
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I114 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 145240
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I115 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I116 i (by omega) (by omega)
    case neg =>
      by_cases h : i.val < 147240
      case pos =>
        by_cases h : i.val < 146240
        case pos =>
          by_cases h : i.val < 145740
          case pos =>
            by_cases h : i.val < 145540
            case pos =>
              by_cases h : i.val < 145440
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I117 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I118 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 145640
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I119 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I120 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 145940
            case pos =>
              by_cases h : i.val < 145840
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I121 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I122 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 146040
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I123 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 146140
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I124 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I125 i (by omega) (by omega)
        case neg =>
          by_cases h : i.val < 146740
          case pos =>
            by_cases h : i.val < 146440
            case pos =>
              by_cases h : i.val < 146340
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I126 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I127 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 146540
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I128 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 146640
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I129 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I130 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 146940
            case pos =>
              by_cases h : i.val < 146840
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I131 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I132 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 147040
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I133 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 147140
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I134 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I135 i (by omega) (by omega)
      case neg =>
        by_cases h : i.val < 148240
        case pos =>
          by_cases h : i.val < 147740
          case pos =>
            by_cases h : i.val < 147440
            case pos =>
              by_cases h : i.val < 147340
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I136 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I137 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 147540
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I138 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 147640
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I139 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I140 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 147940
            case pos =>
              by_cases h : i.val < 147840
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I141 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I142 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 148040
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I143 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 148140
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I144 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I145 i (by omega) (by omega)
        case neg =>
          by_cases h : i.val < 148740
          case pos =>
            by_cases h : i.val < 148440
            case pos =>
              by_cases h : i.val < 148340
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I146 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I147 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 148540
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I148 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 148640
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I149 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I150 i (by omega) (by omega)
          case neg =>
            by_cases h : i.val < 148940
            case pos =>
              by_cases h : i.val < 148840
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I151 i (by omega) (by omega)
              case neg =>
                exact Elkies28.K28ScalarFactorization.Intervals.I152 i (by omega) (by omega)
            case neg =>
              by_cases h : i.val < 149040
              case pos =>
                exact Elkies28.K28ScalarFactorization.Intervals.I153 i (by omega) (by omega)
              case neg =>
                by_cases h : i.val < 149140
                case pos =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I154 i (by omega) (by omega)
                case neg =>
                  exact Elkies28.K28ScalarFactorization.Intervals.I155 i (by omega) (by omega)

#print sig Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows
#print axioms Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows
end Elkies28.K28ScalarFactorization

#print sig Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows
#print axioms Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows
