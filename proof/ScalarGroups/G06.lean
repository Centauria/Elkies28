import ScalarRows.H059
import ScalarRows.H060
import ScalarRows.H061
import ScalarRows.H062
import ScalarRows.H063
import ScalarRows.H064
import ScalarRows.H065
import ScalarRows.H066
import ScalarRows.H067
import ScalarRows.H068
import ScalarRows.H069

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [139640,139740). -/
theorem I060 (i : Fin 149155) (hlo : 139640 ≤ i.val) (hhi : i.val < 139740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 139690
  case pos =>
    by_cases h : i.val < 139665
    case pos =>
      by_cases h : i.val < 139652
      case pos =>
        by_cases h : i.val < 139646
        case pos =>
          by_cases h : i.val < 139643
          case pos =>
            by_cases h : i.val < 139641
            case pos =>
              have hir : i = (139640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139640
            case neg =>
              by_cases h : i.val < 139642
              case pos =>
                have hir : i = (139641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139641
              case neg =>
                have hir : i = (139642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139642
          case neg =>
            by_cases h : i.val < 139644
            case pos =>
              have hir : i = (139643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139643
            case neg =>
              by_cases h : i.val < 139645
              case pos =>
                have hir : i = (139644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139644
              case neg =>
                have hir : i = (139645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139645
        case neg =>
          by_cases h : i.val < 139649
          case pos =>
            by_cases h : i.val < 139647
            case pos =>
              have hir : i = (139646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139646
            case neg =>
              by_cases h : i.val < 139648
              case pos =>
                have hir : i = (139647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139647
              case neg =>
                have hir : i = (139648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139648
          case neg =>
            by_cases h : i.val < 139650
            case pos =>
              have hir : i = (139649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139649
            case neg =>
              by_cases h : i.val < 139651
              case pos =>
                have hir : i = (139650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139650
              case neg =>
                have hir : i = (139651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139651
      case neg =>
        by_cases h : i.val < 139658
        case pos =>
          by_cases h : i.val < 139655
          case pos =>
            by_cases h : i.val < 139653
            case pos =>
              have hir : i = (139652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139652
            case neg =>
              by_cases h : i.val < 139654
              case pos =>
                have hir : i = (139653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139653
              case neg =>
                have hir : i = (139654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139654
          case neg =>
            by_cases h : i.val < 139656
            case pos =>
              have hir : i = (139655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139655
            case neg =>
              by_cases h : i.val < 139657
              case pos =>
                have hir : i = (139656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139656
              case neg =>
                have hir : i = (139657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139657
        case neg =>
          by_cases h : i.val < 139661
          case pos =>
            by_cases h : i.val < 139659
            case pos =>
              have hir : i = (139658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139658
            case neg =>
              by_cases h : i.val < 139660
              case pos =>
                have hir : i = (139659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139659
              case neg =>
                have hir : i = (139660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139660
          case neg =>
            by_cases h : i.val < 139663
            case pos =>
              by_cases h : i.val < 139662
              case pos =>
                have hir : i = (139661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139661
              case neg =>
                have hir : i = (139662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139662
            case neg =>
              by_cases h : i.val < 139664
              case pos =>
                have hir : i = (139663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139663
              case neg =>
                have hir : i = (139664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139664
    case neg =>
      by_cases h : i.val < 139677
      case pos =>
        by_cases h : i.val < 139671
        case pos =>
          by_cases h : i.val < 139668
          case pos =>
            by_cases h : i.val < 139666
            case pos =>
              have hir : i = (139665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139665
            case neg =>
              by_cases h : i.val < 139667
              case pos =>
                have hir : i = (139666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139666
              case neg =>
                have hir : i = (139667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139667
          case neg =>
            by_cases h : i.val < 139669
            case pos =>
              have hir : i = (139668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139668
            case neg =>
              by_cases h : i.val < 139670
              case pos =>
                have hir : i = (139669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139669
              case neg =>
                have hir : i = (139670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139670
        case neg =>
          by_cases h : i.val < 139674
          case pos =>
            by_cases h : i.val < 139672
            case pos =>
              have hir : i = (139671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139671
            case neg =>
              by_cases h : i.val < 139673
              case pos =>
                have hir : i = (139672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139672
              case neg =>
                have hir : i = (139673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139673
          case neg =>
            by_cases h : i.val < 139675
            case pos =>
              have hir : i = (139674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139674
            case neg =>
              by_cases h : i.val < 139676
              case pos =>
                have hir : i = (139675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139675
              case neg =>
                have hir : i = (139676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139676
      case neg =>
        by_cases h : i.val < 139683
        case pos =>
          by_cases h : i.val < 139680
          case pos =>
            by_cases h : i.val < 139678
            case pos =>
              have hir : i = (139677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139677
            case neg =>
              by_cases h : i.val < 139679
              case pos =>
                have hir : i = (139678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139678
              case neg =>
                have hir : i = (139679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139679
          case neg =>
            by_cases h : i.val < 139681
            case pos =>
              have hir : i = (139680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139680
            case neg =>
              by_cases h : i.val < 139682
              case pos =>
                have hir : i = (139681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139681
              case neg =>
                have hir : i = (139682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139682
        case neg =>
          by_cases h : i.val < 139686
          case pos =>
            by_cases h : i.val < 139684
            case pos =>
              have hir : i = (139683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139683
            case neg =>
              by_cases h : i.val < 139685
              case pos =>
                have hir : i = (139684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139684
              case neg =>
                have hir : i = (139685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139685
          case neg =>
            by_cases h : i.val < 139688
            case pos =>
              by_cases h : i.val < 139687
              case pos =>
                have hir : i = (139686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139686
              case neg =>
                have hir : i = (139687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139687
            case neg =>
              by_cases h : i.val < 139689
              case pos =>
                have hir : i = (139688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139688
              case neg =>
                have hir : i = (139689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139689
  case neg =>
    by_cases h : i.val < 139715
    case pos =>
      by_cases h : i.val < 139702
      case pos =>
        by_cases h : i.val < 139696
        case pos =>
          by_cases h : i.val < 139693
          case pos =>
            by_cases h : i.val < 139691
            case pos =>
              have hir : i = (139690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139690
            case neg =>
              by_cases h : i.val < 139692
              case pos =>
                have hir : i = (139691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139691
              case neg =>
                have hir : i = (139692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139692
          case neg =>
            by_cases h : i.val < 139694
            case pos =>
              have hir : i = (139693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139693
            case neg =>
              by_cases h : i.val < 139695
              case pos =>
                have hir : i = (139694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139694
              case neg =>
                have hir : i = (139695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139695
        case neg =>
          by_cases h : i.val < 139699
          case pos =>
            by_cases h : i.val < 139697
            case pos =>
              have hir : i = (139696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139696
            case neg =>
              by_cases h : i.val < 139698
              case pos =>
                have hir : i = (139697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139697
              case neg =>
                have hir : i = (139698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139698
          case neg =>
            by_cases h : i.val < 139700
            case pos =>
              have hir : i = (139699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139699
            case neg =>
              by_cases h : i.val < 139701
              case pos =>
                have hir : i = (139700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139700
              case neg =>
                have hir : i = (139701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139701
      case neg =>
        by_cases h : i.val < 139708
        case pos =>
          by_cases h : i.val < 139705
          case pos =>
            by_cases h : i.val < 139703
            case pos =>
              have hir : i = (139702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139702
            case neg =>
              by_cases h : i.val < 139704
              case pos =>
                have hir : i = (139703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139703
              case neg =>
                have hir : i = (139704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139704
          case neg =>
            by_cases h : i.val < 139706
            case pos =>
              have hir : i = (139705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139705
            case neg =>
              by_cases h : i.val < 139707
              case pos =>
                have hir : i = (139706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139706
              case neg =>
                have hir : i = (139707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139707
        case neg =>
          by_cases h : i.val < 139711
          case pos =>
            by_cases h : i.val < 139709
            case pos =>
              have hir : i = (139708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139708
            case neg =>
              by_cases h : i.val < 139710
              case pos =>
                have hir : i = (139709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139709
              case neg =>
                have hir : i = (139710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139710
          case neg =>
            by_cases h : i.val < 139713
            case pos =>
              by_cases h : i.val < 139712
              case pos =>
                have hir : i = (139711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139711
              case neg =>
                have hir : i = (139712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139712
            case neg =>
              by_cases h : i.val < 139714
              case pos =>
                have hir : i = (139713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139713
              case neg =>
                have hir : i = (139714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139714
    case neg =>
      by_cases h : i.val < 139727
      case pos =>
        by_cases h : i.val < 139721
        case pos =>
          by_cases h : i.val < 139718
          case pos =>
            by_cases h : i.val < 139716
            case pos =>
              have hir : i = (139715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139715
            case neg =>
              by_cases h : i.val < 139717
              case pos =>
                have hir : i = (139716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139716
              case neg =>
                have hir : i = (139717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139717
          case neg =>
            by_cases h : i.val < 139719
            case pos =>
              have hir : i = (139718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139718
            case neg =>
              by_cases h : i.val < 139720
              case pos =>
                have hir : i = (139719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139719
              case neg =>
                have hir : i = (139720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139720
        case neg =>
          by_cases h : i.val < 139724
          case pos =>
            by_cases h : i.val < 139722
            case pos =>
              have hir : i = (139721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139721
            case neg =>
              by_cases h : i.val < 139723
              case pos =>
                have hir : i = (139722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139722
              case neg =>
                have hir : i = (139723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139723
          case neg =>
            by_cases h : i.val < 139725
            case pos =>
              have hir : i = (139724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139724
            case neg =>
              by_cases h : i.val < 139726
              case pos =>
                have hir : i = (139725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139725
              case neg =>
                have hir : i = (139726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139726
      case neg =>
        by_cases h : i.val < 139733
        case pos =>
          by_cases h : i.val < 139730
          case pos =>
            by_cases h : i.val < 139728
            case pos =>
              have hir : i = (139727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139727
            case neg =>
              by_cases h : i.val < 139729
              case pos =>
                have hir : i = (139728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139728
              case neg =>
                have hir : i = (139729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139729
          case neg =>
            by_cases h : i.val < 139731
            case pos =>
              have hir : i = (139730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139730
            case neg =>
              by_cases h : i.val < 139732
              case pos =>
                have hir : i = (139731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139731
              case neg =>
                have hir : i = (139732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139732
        case neg =>
          by_cases h : i.val < 139736
          case pos =>
            by_cases h : i.val < 139734
            case pos =>
              have hir : i = (139733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139733
            case neg =>
              by_cases h : i.val < 139735
              case pos =>
                have hir : i = (139734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139734
              case neg =>
                have hir : i = (139735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139735
          case neg =>
            by_cases h : i.val < 139738
            case pos =>
              by_cases h : i.val < 139737
              case pos =>
                have hir : i = (139736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139736
              case neg =>
                have hir : i = (139737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139737
            case neg =>
              by_cases h : i.val < 139739
              case pos =>
                have hir : i = (139738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139738
              case neg =>
                have hir : i = (139739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I060

/-- The complete scalar relation interval [139740,139840). -/
theorem I061 (i : Fin 149155) (hlo : 139740 ≤ i.val) (hhi : i.val < 139840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 139790
  case pos =>
    by_cases h : i.val < 139765
    case pos =>
      by_cases h : i.val < 139752
      case pos =>
        by_cases h : i.val < 139746
        case pos =>
          by_cases h : i.val < 139743
          case pos =>
            by_cases h : i.val < 139741
            case pos =>
              have hir : i = (139740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139740
            case neg =>
              by_cases h : i.val < 139742
              case pos =>
                have hir : i = (139741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139741
              case neg =>
                have hir : i = (139742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139742
          case neg =>
            by_cases h : i.val < 139744
            case pos =>
              have hir : i = (139743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139743
            case neg =>
              by_cases h : i.val < 139745
              case pos =>
                have hir : i = (139744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139744
              case neg =>
                have hir : i = (139745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139745
        case neg =>
          by_cases h : i.val < 139749
          case pos =>
            by_cases h : i.val < 139747
            case pos =>
              have hir : i = (139746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139746
            case neg =>
              by_cases h : i.val < 139748
              case pos =>
                have hir : i = (139747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139747
              case neg =>
                have hir : i = (139748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139748
          case neg =>
            by_cases h : i.val < 139750
            case pos =>
              have hir : i = (139749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139749
            case neg =>
              by_cases h : i.val < 139751
              case pos =>
                have hir : i = (139750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139750
              case neg =>
                have hir : i = (139751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139751
      case neg =>
        by_cases h : i.val < 139758
        case pos =>
          by_cases h : i.val < 139755
          case pos =>
            by_cases h : i.val < 139753
            case pos =>
              have hir : i = (139752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139752
            case neg =>
              by_cases h : i.val < 139754
              case pos =>
                have hir : i = (139753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139753
              case neg =>
                have hir : i = (139754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139754
          case neg =>
            by_cases h : i.val < 139756
            case pos =>
              have hir : i = (139755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139755
            case neg =>
              by_cases h : i.val < 139757
              case pos =>
                have hir : i = (139756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139756
              case neg =>
                have hir : i = (139757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139757
        case neg =>
          by_cases h : i.val < 139761
          case pos =>
            by_cases h : i.val < 139759
            case pos =>
              have hir : i = (139758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139758
            case neg =>
              by_cases h : i.val < 139760
              case pos =>
                have hir : i = (139759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139759
              case neg =>
                have hir : i = (139760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139760
          case neg =>
            by_cases h : i.val < 139763
            case pos =>
              by_cases h : i.val < 139762
              case pos =>
                have hir : i = (139761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139761
              case neg =>
                have hir : i = (139762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139762
            case neg =>
              by_cases h : i.val < 139764
              case pos =>
                have hir : i = (139763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139763
              case neg =>
                have hir : i = (139764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139764
    case neg =>
      by_cases h : i.val < 139777
      case pos =>
        by_cases h : i.val < 139771
        case pos =>
          by_cases h : i.val < 139768
          case pos =>
            by_cases h : i.val < 139766
            case pos =>
              have hir : i = (139765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139765
            case neg =>
              by_cases h : i.val < 139767
              case pos =>
                have hir : i = (139766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139766
              case neg =>
                have hir : i = (139767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139767
          case neg =>
            by_cases h : i.val < 139769
            case pos =>
              have hir : i = (139768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139768
            case neg =>
              by_cases h : i.val < 139770
              case pos =>
                have hir : i = (139769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139769
              case neg =>
                have hir : i = (139770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139770
        case neg =>
          by_cases h : i.val < 139774
          case pos =>
            by_cases h : i.val < 139772
            case pos =>
              have hir : i = (139771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139771
            case neg =>
              by_cases h : i.val < 139773
              case pos =>
                have hir : i = (139772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139772
              case neg =>
                have hir : i = (139773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139773
          case neg =>
            by_cases h : i.val < 139775
            case pos =>
              have hir : i = (139774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139774
            case neg =>
              by_cases h : i.val < 139776
              case pos =>
                have hir : i = (139775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139775
              case neg =>
                have hir : i = (139776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139776
      case neg =>
        by_cases h : i.val < 139783
        case pos =>
          by_cases h : i.val < 139780
          case pos =>
            by_cases h : i.val < 139778
            case pos =>
              have hir : i = (139777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139777
            case neg =>
              by_cases h : i.val < 139779
              case pos =>
                have hir : i = (139778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139778
              case neg =>
                have hir : i = (139779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139779
          case neg =>
            by_cases h : i.val < 139781
            case pos =>
              have hir : i = (139780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139780
            case neg =>
              by_cases h : i.val < 139782
              case pos =>
                have hir : i = (139781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139781
              case neg =>
                have hir : i = (139782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139782
        case neg =>
          by_cases h : i.val < 139786
          case pos =>
            by_cases h : i.val < 139784
            case pos =>
              have hir : i = (139783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139783
            case neg =>
              by_cases h : i.val < 139785
              case pos =>
                have hir : i = (139784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139784
              case neg =>
                have hir : i = (139785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139785
          case neg =>
            by_cases h : i.val < 139788
            case pos =>
              by_cases h : i.val < 139787
              case pos =>
                have hir : i = (139786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139786
              case neg =>
                have hir : i = (139787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139787
            case neg =>
              by_cases h : i.val < 139789
              case pos =>
                have hir : i = (139788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139788
              case neg =>
                have hir : i = (139789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139789
  case neg =>
    by_cases h : i.val < 139815
    case pos =>
      by_cases h : i.val < 139802
      case pos =>
        by_cases h : i.val < 139796
        case pos =>
          by_cases h : i.val < 139793
          case pos =>
            by_cases h : i.val < 139791
            case pos =>
              have hir : i = (139790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139790
            case neg =>
              by_cases h : i.val < 139792
              case pos =>
                have hir : i = (139791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139791
              case neg =>
                have hir : i = (139792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139792
          case neg =>
            by_cases h : i.val < 139794
            case pos =>
              have hir : i = (139793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139793
            case neg =>
              by_cases h : i.val < 139795
              case pos =>
                have hir : i = (139794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139794
              case neg =>
                have hir : i = (139795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139795
        case neg =>
          by_cases h : i.val < 139799
          case pos =>
            by_cases h : i.val < 139797
            case pos =>
              have hir : i = (139796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139796
            case neg =>
              by_cases h : i.val < 139798
              case pos =>
                have hir : i = (139797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139797
              case neg =>
                have hir : i = (139798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139798
          case neg =>
            by_cases h : i.val < 139800
            case pos =>
              have hir : i = (139799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139799
            case neg =>
              by_cases h : i.val < 139801
              case pos =>
                have hir : i = (139800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139800
              case neg =>
                have hir : i = (139801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139801
      case neg =>
        by_cases h : i.val < 139808
        case pos =>
          by_cases h : i.val < 139805
          case pos =>
            by_cases h : i.val < 139803
            case pos =>
              have hir : i = (139802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139802
            case neg =>
              by_cases h : i.val < 139804
              case pos =>
                have hir : i = (139803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139803
              case neg =>
                have hir : i = (139804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139804
          case neg =>
            by_cases h : i.val < 139806
            case pos =>
              have hir : i = (139805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139805
            case neg =>
              by_cases h : i.val < 139807
              case pos =>
                have hir : i = (139806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139806
              case neg =>
                have hir : i = (139807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139807
        case neg =>
          by_cases h : i.val < 139811
          case pos =>
            by_cases h : i.val < 139809
            case pos =>
              have hir : i = (139808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139808
            case neg =>
              by_cases h : i.val < 139810
              case pos =>
                have hir : i = (139809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139809
              case neg =>
                have hir : i = (139810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139810
          case neg =>
            by_cases h : i.val < 139813
            case pos =>
              by_cases h : i.val < 139812
              case pos =>
                have hir : i = (139811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139811
              case neg =>
                have hir : i = (139812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139812
            case neg =>
              by_cases h : i.val < 139814
              case pos =>
                have hir : i = (139813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139813
              case neg =>
                have hir : i = (139814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139814
    case neg =>
      by_cases h : i.val < 139827
      case pos =>
        by_cases h : i.val < 139821
        case pos =>
          by_cases h : i.val < 139818
          case pos =>
            by_cases h : i.val < 139816
            case pos =>
              have hir : i = (139815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139815
            case neg =>
              by_cases h : i.val < 139817
              case pos =>
                have hir : i = (139816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139816
              case neg =>
                have hir : i = (139817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139817
          case neg =>
            by_cases h : i.val < 139819
            case pos =>
              have hir : i = (139818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139818
            case neg =>
              by_cases h : i.val < 139820
              case pos =>
                have hir : i = (139819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139819
              case neg =>
                have hir : i = (139820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139820
        case neg =>
          by_cases h : i.val < 139824
          case pos =>
            by_cases h : i.val < 139822
            case pos =>
              have hir : i = (139821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139821
            case neg =>
              by_cases h : i.val < 139823
              case pos =>
                have hir : i = (139822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139822
              case neg =>
                have hir : i = (139823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139823
          case neg =>
            by_cases h : i.val < 139825
            case pos =>
              have hir : i = (139824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139824
            case neg =>
              by_cases h : i.val < 139826
              case pos =>
                have hir : i = (139825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139825
              case neg =>
                have hir : i = (139826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139826
      case neg =>
        by_cases h : i.val < 139833
        case pos =>
          by_cases h : i.val < 139830
          case pos =>
            by_cases h : i.val < 139828
            case pos =>
              have hir : i = (139827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139827
            case neg =>
              by_cases h : i.val < 139829
              case pos =>
                have hir : i = (139828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139828
              case neg =>
                have hir : i = (139829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139829
          case neg =>
            by_cases h : i.val < 139831
            case pos =>
              have hir : i = (139830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139830
            case neg =>
              by_cases h : i.val < 139832
              case pos =>
                have hir : i = (139831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139831
              case neg =>
                have hir : i = (139832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139832
        case neg =>
          by_cases h : i.val < 139836
          case pos =>
            by_cases h : i.val < 139834
            case pos =>
              have hir : i = (139833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139833
            case neg =>
              by_cases h : i.val < 139835
              case pos =>
                have hir : i = (139834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139834
              case neg =>
                have hir : i = (139835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139835
          case neg =>
            by_cases h : i.val < 139838
            case pos =>
              by_cases h : i.val < 139837
              case pos =>
                have hir : i = (139836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139836
              case neg =>
                have hir : i = (139837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139837
            case neg =>
              by_cases h : i.val < 139839
              case pos =>
                have hir : i = (139838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139838
              case neg =>
                have hir : i = (139839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I061

/-- The complete scalar relation interval [139840,139940). -/
theorem I062 (i : Fin 149155) (hlo : 139840 ≤ i.val) (hhi : i.val < 139940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 139890
  case pos =>
    by_cases h : i.val < 139865
    case pos =>
      by_cases h : i.val < 139852
      case pos =>
        by_cases h : i.val < 139846
        case pos =>
          by_cases h : i.val < 139843
          case pos =>
            by_cases h : i.val < 139841
            case pos =>
              have hir : i = (139840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139840
            case neg =>
              by_cases h : i.val < 139842
              case pos =>
                have hir : i = (139841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139841
              case neg =>
                have hir : i = (139842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139842
          case neg =>
            by_cases h : i.val < 139844
            case pos =>
              have hir : i = (139843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139843
            case neg =>
              by_cases h : i.val < 139845
              case pos =>
                have hir : i = (139844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139844
              case neg =>
                have hir : i = (139845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139845
        case neg =>
          by_cases h : i.val < 139849
          case pos =>
            by_cases h : i.val < 139847
            case pos =>
              have hir : i = (139846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139846
            case neg =>
              by_cases h : i.val < 139848
              case pos =>
                have hir : i = (139847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139847
              case neg =>
                have hir : i = (139848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139848
          case neg =>
            by_cases h : i.val < 139850
            case pos =>
              have hir : i = (139849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139849
            case neg =>
              by_cases h : i.val < 139851
              case pos =>
                have hir : i = (139850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139850
              case neg =>
                have hir : i = (139851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139851
      case neg =>
        by_cases h : i.val < 139858
        case pos =>
          by_cases h : i.val < 139855
          case pos =>
            by_cases h : i.val < 139853
            case pos =>
              have hir : i = (139852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139852
            case neg =>
              by_cases h : i.val < 139854
              case pos =>
                have hir : i = (139853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139853
              case neg =>
                have hir : i = (139854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139854
          case neg =>
            by_cases h : i.val < 139856
            case pos =>
              have hir : i = (139855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139855
            case neg =>
              by_cases h : i.val < 139857
              case pos =>
                have hir : i = (139856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139856
              case neg =>
                have hir : i = (139857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139857
        case neg =>
          by_cases h : i.val < 139861
          case pos =>
            by_cases h : i.val < 139859
            case pos =>
              have hir : i = (139858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139858
            case neg =>
              by_cases h : i.val < 139860
              case pos =>
                have hir : i = (139859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139859
              case neg =>
                have hir : i = (139860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139860
          case neg =>
            by_cases h : i.val < 139863
            case pos =>
              by_cases h : i.val < 139862
              case pos =>
                have hir : i = (139861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139861
              case neg =>
                have hir : i = (139862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139862
            case neg =>
              by_cases h : i.val < 139864
              case pos =>
                have hir : i = (139863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139863
              case neg =>
                have hir : i = (139864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139864
    case neg =>
      by_cases h : i.val < 139877
      case pos =>
        by_cases h : i.val < 139871
        case pos =>
          by_cases h : i.val < 139868
          case pos =>
            by_cases h : i.val < 139866
            case pos =>
              have hir : i = (139865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139865
            case neg =>
              by_cases h : i.val < 139867
              case pos =>
                have hir : i = (139866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139866
              case neg =>
                have hir : i = (139867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139867
          case neg =>
            by_cases h : i.val < 139869
            case pos =>
              have hir : i = (139868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139868
            case neg =>
              by_cases h : i.val < 139870
              case pos =>
                have hir : i = (139869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139869
              case neg =>
                have hir : i = (139870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139870
        case neg =>
          by_cases h : i.val < 139874
          case pos =>
            by_cases h : i.val < 139872
            case pos =>
              have hir : i = (139871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139871
            case neg =>
              by_cases h : i.val < 139873
              case pos =>
                have hir : i = (139872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139872
              case neg =>
                have hir : i = (139873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139873
          case neg =>
            by_cases h : i.val < 139875
            case pos =>
              have hir : i = (139874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139874
            case neg =>
              by_cases h : i.val < 139876
              case pos =>
                have hir : i = (139875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139875
              case neg =>
                have hir : i = (139876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139876
      case neg =>
        by_cases h : i.val < 139883
        case pos =>
          by_cases h : i.val < 139880
          case pos =>
            by_cases h : i.val < 139878
            case pos =>
              have hir : i = (139877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139877
            case neg =>
              by_cases h : i.val < 139879
              case pos =>
                have hir : i = (139878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139878
              case neg =>
                have hir : i = (139879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139879
          case neg =>
            by_cases h : i.val < 139881
            case pos =>
              have hir : i = (139880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139880
            case neg =>
              by_cases h : i.val < 139882
              case pos =>
                have hir : i = (139881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139881
              case neg =>
                have hir : i = (139882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139882
        case neg =>
          by_cases h : i.val < 139886
          case pos =>
            by_cases h : i.val < 139884
            case pos =>
              have hir : i = (139883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139883
            case neg =>
              by_cases h : i.val < 139885
              case pos =>
                have hir : i = (139884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139884
              case neg =>
                have hir : i = (139885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139885
          case neg =>
            by_cases h : i.val < 139888
            case pos =>
              by_cases h : i.val < 139887
              case pos =>
                have hir : i = (139886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139886
              case neg =>
                have hir : i = (139887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139887
            case neg =>
              by_cases h : i.val < 139889
              case pos =>
                have hir : i = (139888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139888
              case neg =>
                have hir : i = (139889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139889
  case neg =>
    by_cases h : i.val < 139915
    case pos =>
      by_cases h : i.val < 139902
      case pos =>
        by_cases h : i.val < 139896
        case pos =>
          by_cases h : i.val < 139893
          case pos =>
            by_cases h : i.val < 139891
            case pos =>
              have hir : i = (139890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139890
            case neg =>
              by_cases h : i.val < 139892
              case pos =>
                have hir : i = (139891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139891
              case neg =>
                have hir : i = (139892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139892
          case neg =>
            by_cases h : i.val < 139894
            case pos =>
              have hir : i = (139893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139893
            case neg =>
              by_cases h : i.val < 139895
              case pos =>
                have hir : i = (139894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139894
              case neg =>
                have hir : i = (139895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139895
        case neg =>
          by_cases h : i.val < 139899
          case pos =>
            by_cases h : i.val < 139897
            case pos =>
              have hir : i = (139896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139896
            case neg =>
              by_cases h : i.val < 139898
              case pos =>
                have hir : i = (139897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139897
              case neg =>
                have hir : i = (139898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139898
          case neg =>
            by_cases h : i.val < 139900
            case pos =>
              have hir : i = (139899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139899
            case neg =>
              by_cases h : i.val < 139901
              case pos =>
                have hir : i = (139900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139900
              case neg =>
                have hir : i = (139901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139901
      case neg =>
        by_cases h : i.val < 139908
        case pos =>
          by_cases h : i.val < 139905
          case pos =>
            by_cases h : i.val < 139903
            case pos =>
              have hir : i = (139902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139902
            case neg =>
              by_cases h : i.val < 139904
              case pos =>
                have hir : i = (139903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139903
              case neg =>
                have hir : i = (139904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139904
          case neg =>
            by_cases h : i.val < 139906
            case pos =>
              have hir : i = (139905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139905
            case neg =>
              by_cases h : i.val < 139907
              case pos =>
                have hir : i = (139906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139906
              case neg =>
                have hir : i = (139907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139907
        case neg =>
          by_cases h : i.val < 139911
          case pos =>
            by_cases h : i.val < 139909
            case pos =>
              have hir : i = (139908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139908
            case neg =>
              by_cases h : i.val < 139910
              case pos =>
                have hir : i = (139909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139909
              case neg =>
                have hir : i = (139910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139910
          case neg =>
            by_cases h : i.val < 139913
            case pos =>
              by_cases h : i.val < 139912
              case pos =>
                have hir : i = (139911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139911
              case neg =>
                have hir : i = (139912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139912
            case neg =>
              by_cases h : i.val < 139914
              case pos =>
                have hir : i = (139913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139913
              case neg =>
                have hir : i = (139914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139914
    case neg =>
      by_cases h : i.val < 139927
      case pos =>
        by_cases h : i.val < 139921
        case pos =>
          by_cases h : i.val < 139918
          case pos =>
            by_cases h : i.val < 139916
            case pos =>
              have hir : i = (139915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139915
            case neg =>
              by_cases h : i.val < 139917
              case pos =>
                have hir : i = (139916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139916
              case neg =>
                have hir : i = (139917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139917
          case neg =>
            by_cases h : i.val < 139919
            case pos =>
              have hir : i = (139918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139918
            case neg =>
              by_cases h : i.val < 139920
              case pos =>
                have hir : i = (139919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139919
              case neg =>
                have hir : i = (139920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139920
        case neg =>
          by_cases h : i.val < 139924
          case pos =>
            by_cases h : i.val < 139922
            case pos =>
              have hir : i = (139921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139921
            case neg =>
              by_cases h : i.val < 139923
              case pos =>
                have hir : i = (139922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139922
              case neg =>
                have hir : i = (139923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139923
          case neg =>
            by_cases h : i.val < 139925
            case pos =>
              have hir : i = (139924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139924
            case neg =>
              by_cases h : i.val < 139926
              case pos =>
                have hir : i = (139925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139925
              case neg =>
                have hir : i = (139926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139926
      case neg =>
        by_cases h : i.val < 139933
        case pos =>
          by_cases h : i.val < 139930
          case pos =>
            by_cases h : i.val < 139928
            case pos =>
              have hir : i = (139927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139927
            case neg =>
              by_cases h : i.val < 139929
              case pos =>
                have hir : i = (139928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139928
              case neg =>
                have hir : i = (139929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139929
          case neg =>
            by_cases h : i.val < 139931
            case pos =>
              have hir : i = (139930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139930
            case neg =>
              by_cases h : i.val < 139932
              case pos =>
                have hir : i = (139931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139931
              case neg =>
                have hir : i = (139932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139932
        case neg =>
          by_cases h : i.val < 139936
          case pos =>
            by_cases h : i.val < 139934
            case pos =>
              have hir : i = (139933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139933
            case neg =>
              by_cases h : i.val < 139935
              case pos =>
                have hir : i = (139934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139934
              case neg =>
                have hir : i = (139935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139935
          case neg =>
            by_cases h : i.val < 139938
            case pos =>
              by_cases h : i.val < 139937
              case pos =>
                have hir : i = (139936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139936
              case neg =>
                have hir : i = (139937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139937
            case neg =>
              by_cases h : i.val < 139939
              case pos =>
                have hir : i = (139938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139938
              case neg =>
                have hir : i = (139939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I062

/-- The complete scalar relation interval [139940,140040). -/
theorem I063 (i : Fin 149155) (hlo : 139940 ≤ i.val) (hhi : i.val < 140040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 139990
  case pos =>
    by_cases h : i.val < 139965
    case pos =>
      by_cases h : i.val < 139952
      case pos =>
        by_cases h : i.val < 139946
        case pos =>
          by_cases h : i.val < 139943
          case pos =>
            by_cases h : i.val < 139941
            case pos =>
              have hir : i = (139940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139940
            case neg =>
              by_cases h : i.val < 139942
              case pos =>
                have hir : i = (139941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139941
              case neg =>
                have hir : i = (139942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139942
          case neg =>
            by_cases h : i.val < 139944
            case pos =>
              have hir : i = (139943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139943
            case neg =>
              by_cases h : i.val < 139945
              case pos =>
                have hir : i = (139944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139944
              case neg =>
                have hir : i = (139945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139945
        case neg =>
          by_cases h : i.val < 139949
          case pos =>
            by_cases h : i.val < 139947
            case pos =>
              have hir : i = (139946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139946
            case neg =>
              by_cases h : i.val < 139948
              case pos =>
                have hir : i = (139947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139947
              case neg =>
                have hir : i = (139948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139948
          case neg =>
            by_cases h : i.val < 139950
            case pos =>
              have hir : i = (139949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139949
            case neg =>
              by_cases h : i.val < 139951
              case pos =>
                have hir : i = (139950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139950
              case neg =>
                have hir : i = (139951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139951
      case neg =>
        by_cases h : i.val < 139958
        case pos =>
          by_cases h : i.val < 139955
          case pos =>
            by_cases h : i.val < 139953
            case pos =>
              have hir : i = (139952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139952
            case neg =>
              by_cases h : i.val < 139954
              case pos =>
                have hir : i = (139953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139953
              case neg =>
                have hir : i = (139954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139954
          case neg =>
            by_cases h : i.val < 139956
            case pos =>
              have hir : i = (139955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139955
            case neg =>
              by_cases h : i.val < 139957
              case pos =>
                have hir : i = (139956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139956
              case neg =>
                have hir : i = (139957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139957
        case neg =>
          by_cases h : i.val < 139961
          case pos =>
            by_cases h : i.val < 139959
            case pos =>
              have hir : i = (139958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139958
            case neg =>
              by_cases h : i.val < 139960
              case pos =>
                have hir : i = (139959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139959
              case neg =>
                have hir : i = (139960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139960
          case neg =>
            by_cases h : i.val < 139963
            case pos =>
              by_cases h : i.val < 139962
              case pos =>
                have hir : i = (139961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139961
              case neg =>
                have hir : i = (139962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139962
            case neg =>
              by_cases h : i.val < 139964
              case pos =>
                have hir : i = (139963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139963
              case neg =>
                have hir : i = (139964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139964
    case neg =>
      by_cases h : i.val < 139977
      case pos =>
        by_cases h : i.val < 139971
        case pos =>
          by_cases h : i.val < 139968
          case pos =>
            by_cases h : i.val < 139966
            case pos =>
              have hir : i = (139965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139965
            case neg =>
              by_cases h : i.val < 139967
              case pos =>
                have hir : i = (139966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139966
              case neg =>
                have hir : i = (139967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139967
          case neg =>
            by_cases h : i.val < 139969
            case pos =>
              have hir : i = (139968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139968
            case neg =>
              by_cases h : i.val < 139970
              case pos =>
                have hir : i = (139969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139969
              case neg =>
                have hir : i = (139970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139970
        case neg =>
          by_cases h : i.val < 139974
          case pos =>
            by_cases h : i.val < 139972
            case pos =>
              have hir : i = (139971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139971
            case neg =>
              by_cases h : i.val < 139973
              case pos =>
                have hir : i = (139972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139972
              case neg =>
                have hir : i = (139973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139973
          case neg =>
            by_cases h : i.val < 139975
            case pos =>
              have hir : i = (139974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139974
            case neg =>
              by_cases h : i.val < 139976
              case pos =>
                have hir : i = (139975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139975
              case neg =>
                have hir : i = (139976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139976
      case neg =>
        by_cases h : i.val < 139983
        case pos =>
          by_cases h : i.val < 139980
          case pos =>
            by_cases h : i.val < 139978
            case pos =>
              have hir : i = (139977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139977
            case neg =>
              by_cases h : i.val < 139979
              case pos =>
                have hir : i = (139978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139978
              case neg =>
                have hir : i = (139979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139979
          case neg =>
            by_cases h : i.val < 139981
            case pos =>
              have hir : i = (139980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139980
            case neg =>
              by_cases h : i.val < 139982
              case pos =>
                have hir : i = (139981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139981
              case neg =>
                have hir : i = (139982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139982
        case neg =>
          by_cases h : i.val < 139986
          case pos =>
            by_cases h : i.val < 139984
            case pos =>
              have hir : i = (139983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139983
            case neg =>
              by_cases h : i.val < 139985
              case pos =>
                have hir : i = (139984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139984
              case neg =>
                have hir : i = (139985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139985
          case neg =>
            by_cases h : i.val < 139988
            case pos =>
              by_cases h : i.val < 139987
              case pos =>
                have hir : i = (139986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139986
              case neg =>
                have hir : i = (139987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139987
            case neg =>
              by_cases h : i.val < 139989
              case pos =>
                have hir : i = (139988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139988
              case neg =>
                have hir : i = (139989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139989
  case neg =>
    by_cases h : i.val < 140015
    case pos =>
      by_cases h : i.val < 140002
      case pos =>
        by_cases h : i.val < 139996
        case pos =>
          by_cases h : i.val < 139993
          case pos =>
            by_cases h : i.val < 139991
            case pos =>
              have hir : i = (139990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139990
            case neg =>
              by_cases h : i.val < 139992
              case pos =>
                have hir : i = (139991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139991
              case neg =>
                have hir : i = (139992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139992
          case neg =>
            by_cases h : i.val < 139994
            case pos =>
              have hir : i = (139993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139993
            case neg =>
              by_cases h : i.val < 139995
              case pos =>
                have hir : i = (139994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139994
              case neg =>
                have hir : i = (139995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139995
        case neg =>
          by_cases h : i.val < 139999
          case pos =>
            by_cases h : i.val < 139997
            case pos =>
              have hir : i = (139996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139996
            case neg =>
              by_cases h : i.val < 139998
              case pos =>
                have hir : i = (139997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139997
              case neg =>
                have hir : i = (139998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139998
          case neg =>
            by_cases h : i.val < 140000
            case pos =>
              have hir : i = (139999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139999
            case neg =>
              by_cases h : i.val < 140001
              case pos =>
                have hir : i = (140000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140000
              case neg =>
                have hir : i = (140001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140001
      case neg =>
        by_cases h : i.val < 140008
        case pos =>
          by_cases h : i.val < 140005
          case pos =>
            by_cases h : i.val < 140003
            case pos =>
              have hir : i = (140002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140002
            case neg =>
              by_cases h : i.val < 140004
              case pos =>
                have hir : i = (140003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140003
              case neg =>
                have hir : i = (140004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140004
          case neg =>
            by_cases h : i.val < 140006
            case pos =>
              have hir : i = (140005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140005
            case neg =>
              by_cases h : i.val < 140007
              case pos =>
                have hir : i = (140006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140006
              case neg =>
                have hir : i = (140007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140007
        case neg =>
          by_cases h : i.val < 140011
          case pos =>
            by_cases h : i.val < 140009
            case pos =>
              have hir : i = (140008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140008
            case neg =>
              by_cases h : i.val < 140010
              case pos =>
                have hir : i = (140009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140009
              case neg =>
                have hir : i = (140010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140010
          case neg =>
            by_cases h : i.val < 140013
            case pos =>
              by_cases h : i.val < 140012
              case pos =>
                have hir : i = (140011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140011
              case neg =>
                have hir : i = (140012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140012
            case neg =>
              by_cases h : i.val < 140014
              case pos =>
                have hir : i = (140013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140013
              case neg =>
                have hir : i = (140014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140014
    case neg =>
      by_cases h : i.val < 140027
      case pos =>
        by_cases h : i.val < 140021
        case pos =>
          by_cases h : i.val < 140018
          case pos =>
            by_cases h : i.val < 140016
            case pos =>
              have hir : i = (140015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140015
            case neg =>
              by_cases h : i.val < 140017
              case pos =>
                have hir : i = (140016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140016
              case neg =>
                have hir : i = (140017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140017
          case neg =>
            by_cases h : i.val < 140019
            case pos =>
              have hir : i = (140018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140018
            case neg =>
              by_cases h : i.val < 140020
              case pos =>
                have hir : i = (140019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140019
              case neg =>
                have hir : i = (140020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140020
        case neg =>
          by_cases h : i.val < 140024
          case pos =>
            by_cases h : i.val < 140022
            case pos =>
              have hir : i = (140021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140021
            case neg =>
              by_cases h : i.val < 140023
              case pos =>
                have hir : i = (140022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140022
              case neg =>
                have hir : i = (140023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140023
          case neg =>
            by_cases h : i.val < 140025
            case pos =>
              have hir : i = (140024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140024
            case neg =>
              by_cases h : i.val < 140026
              case pos =>
                have hir : i = (140025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140025
              case neg =>
                have hir : i = (140026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140026
      case neg =>
        by_cases h : i.val < 140033
        case pos =>
          by_cases h : i.val < 140030
          case pos =>
            by_cases h : i.val < 140028
            case pos =>
              have hir : i = (140027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140027
            case neg =>
              by_cases h : i.val < 140029
              case pos =>
                have hir : i = (140028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140028
              case neg =>
                have hir : i = (140029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140029
          case neg =>
            by_cases h : i.val < 140031
            case pos =>
              have hir : i = (140030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140030
            case neg =>
              by_cases h : i.val < 140032
              case pos =>
                have hir : i = (140031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140031
              case neg =>
                have hir : i = (140032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140032
        case neg =>
          by_cases h : i.val < 140036
          case pos =>
            by_cases h : i.val < 140034
            case pos =>
              have hir : i = (140033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140033
            case neg =>
              by_cases h : i.val < 140035
              case pos =>
                have hir : i = (140034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140034
              case neg =>
                have hir : i = (140035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140035
          case neg =>
            by_cases h : i.val < 140038
            case pos =>
              by_cases h : i.val < 140037
              case pos =>
                have hir : i = (140036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140036
              case neg =>
                have hir : i = (140037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140037
            case neg =>
              by_cases h : i.val < 140039
              case pos =>
                have hir : i = (140038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140038
              case neg =>
                have hir : i = (140039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I063

/-- The complete scalar relation interval [140040,140140). -/
theorem I064 (i : Fin 149155) (hlo : 140040 ≤ i.val) (hhi : i.val < 140140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 140090
  case pos =>
    by_cases h : i.val < 140065
    case pos =>
      by_cases h : i.val < 140052
      case pos =>
        by_cases h : i.val < 140046
        case pos =>
          by_cases h : i.val < 140043
          case pos =>
            by_cases h : i.val < 140041
            case pos =>
              have hir : i = (140040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140040
            case neg =>
              by_cases h : i.val < 140042
              case pos =>
                have hir : i = (140041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140041
              case neg =>
                have hir : i = (140042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140042
          case neg =>
            by_cases h : i.val < 140044
            case pos =>
              have hir : i = (140043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140043
            case neg =>
              by_cases h : i.val < 140045
              case pos =>
                have hir : i = (140044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140044
              case neg =>
                have hir : i = (140045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140045
        case neg =>
          by_cases h : i.val < 140049
          case pos =>
            by_cases h : i.val < 140047
            case pos =>
              have hir : i = (140046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140046
            case neg =>
              by_cases h : i.val < 140048
              case pos =>
                have hir : i = (140047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140047
              case neg =>
                have hir : i = (140048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140048
          case neg =>
            by_cases h : i.val < 140050
            case pos =>
              have hir : i = (140049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140049
            case neg =>
              by_cases h : i.val < 140051
              case pos =>
                have hir : i = (140050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140050
              case neg =>
                have hir : i = (140051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140051
      case neg =>
        by_cases h : i.val < 140058
        case pos =>
          by_cases h : i.val < 140055
          case pos =>
            by_cases h : i.val < 140053
            case pos =>
              have hir : i = (140052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140052
            case neg =>
              by_cases h : i.val < 140054
              case pos =>
                have hir : i = (140053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140053
              case neg =>
                have hir : i = (140054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140054
          case neg =>
            by_cases h : i.val < 140056
            case pos =>
              have hir : i = (140055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140055
            case neg =>
              by_cases h : i.val < 140057
              case pos =>
                have hir : i = (140056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140056
              case neg =>
                have hir : i = (140057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140057
        case neg =>
          by_cases h : i.val < 140061
          case pos =>
            by_cases h : i.val < 140059
            case pos =>
              have hir : i = (140058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140058
            case neg =>
              by_cases h : i.val < 140060
              case pos =>
                have hir : i = (140059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140059
              case neg =>
                have hir : i = (140060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140060
          case neg =>
            by_cases h : i.val < 140063
            case pos =>
              by_cases h : i.val < 140062
              case pos =>
                have hir : i = (140061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140061
              case neg =>
                have hir : i = (140062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140062
            case neg =>
              by_cases h : i.val < 140064
              case pos =>
                have hir : i = (140063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140063
              case neg =>
                have hir : i = (140064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140064
    case neg =>
      by_cases h : i.val < 140077
      case pos =>
        by_cases h : i.val < 140071
        case pos =>
          by_cases h : i.val < 140068
          case pos =>
            by_cases h : i.val < 140066
            case pos =>
              have hir : i = (140065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140065
            case neg =>
              by_cases h : i.val < 140067
              case pos =>
                have hir : i = (140066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140066
              case neg =>
                have hir : i = (140067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140067
          case neg =>
            by_cases h : i.val < 140069
            case pos =>
              have hir : i = (140068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140068
            case neg =>
              by_cases h : i.val < 140070
              case pos =>
                have hir : i = (140069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140069
              case neg =>
                have hir : i = (140070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140070
        case neg =>
          by_cases h : i.val < 140074
          case pos =>
            by_cases h : i.val < 140072
            case pos =>
              have hir : i = (140071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140071
            case neg =>
              by_cases h : i.val < 140073
              case pos =>
                have hir : i = (140072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140072
              case neg =>
                have hir : i = (140073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140073
          case neg =>
            by_cases h : i.val < 140075
            case pos =>
              have hir : i = (140074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140074
            case neg =>
              by_cases h : i.val < 140076
              case pos =>
                have hir : i = (140075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140075
              case neg =>
                have hir : i = (140076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140076
      case neg =>
        by_cases h : i.val < 140083
        case pos =>
          by_cases h : i.val < 140080
          case pos =>
            by_cases h : i.val < 140078
            case pos =>
              have hir : i = (140077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140077
            case neg =>
              by_cases h : i.val < 140079
              case pos =>
                have hir : i = (140078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140078
              case neg =>
                have hir : i = (140079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140079
          case neg =>
            by_cases h : i.val < 140081
            case pos =>
              have hir : i = (140080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140080
            case neg =>
              by_cases h : i.val < 140082
              case pos =>
                have hir : i = (140081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140081
              case neg =>
                have hir : i = (140082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140082
        case neg =>
          by_cases h : i.val < 140086
          case pos =>
            by_cases h : i.val < 140084
            case pos =>
              have hir : i = (140083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140083
            case neg =>
              by_cases h : i.val < 140085
              case pos =>
                have hir : i = (140084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140084
              case neg =>
                have hir : i = (140085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140085
          case neg =>
            by_cases h : i.val < 140088
            case pos =>
              by_cases h : i.val < 140087
              case pos =>
                have hir : i = (140086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140086
              case neg =>
                have hir : i = (140087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140087
            case neg =>
              by_cases h : i.val < 140089
              case pos =>
                have hir : i = (140088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140088
              case neg =>
                have hir : i = (140089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140089
  case neg =>
    by_cases h : i.val < 140115
    case pos =>
      by_cases h : i.val < 140102
      case pos =>
        by_cases h : i.val < 140096
        case pos =>
          by_cases h : i.val < 140093
          case pos =>
            by_cases h : i.val < 140091
            case pos =>
              have hir : i = (140090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140090
            case neg =>
              by_cases h : i.val < 140092
              case pos =>
                have hir : i = (140091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140091
              case neg =>
                have hir : i = (140092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140092
          case neg =>
            by_cases h : i.val < 140094
            case pos =>
              have hir : i = (140093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140093
            case neg =>
              by_cases h : i.val < 140095
              case pos =>
                have hir : i = (140094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140094
              case neg =>
                have hir : i = (140095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140095
        case neg =>
          by_cases h : i.val < 140099
          case pos =>
            by_cases h : i.val < 140097
            case pos =>
              have hir : i = (140096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140096
            case neg =>
              by_cases h : i.val < 140098
              case pos =>
                have hir : i = (140097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140097
              case neg =>
                have hir : i = (140098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140098
          case neg =>
            by_cases h : i.val < 140100
            case pos =>
              have hir : i = (140099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140099
            case neg =>
              by_cases h : i.val < 140101
              case pos =>
                have hir : i = (140100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140100
              case neg =>
                have hir : i = (140101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140101
      case neg =>
        by_cases h : i.val < 140108
        case pos =>
          by_cases h : i.val < 140105
          case pos =>
            by_cases h : i.val < 140103
            case pos =>
              have hir : i = (140102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140102
            case neg =>
              by_cases h : i.val < 140104
              case pos =>
                have hir : i = (140103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140103
              case neg =>
                have hir : i = (140104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140104
          case neg =>
            by_cases h : i.val < 140106
            case pos =>
              have hir : i = (140105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140105
            case neg =>
              by_cases h : i.val < 140107
              case pos =>
                have hir : i = (140106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140106
              case neg =>
                have hir : i = (140107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140107
        case neg =>
          by_cases h : i.val < 140111
          case pos =>
            by_cases h : i.val < 140109
            case pos =>
              have hir : i = (140108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140108
            case neg =>
              by_cases h : i.val < 140110
              case pos =>
                have hir : i = (140109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140109
              case neg =>
                have hir : i = (140110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140110
          case neg =>
            by_cases h : i.val < 140113
            case pos =>
              by_cases h : i.val < 140112
              case pos =>
                have hir : i = (140111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140111
              case neg =>
                have hir : i = (140112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140112
            case neg =>
              by_cases h : i.val < 140114
              case pos =>
                have hir : i = (140113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140113
              case neg =>
                have hir : i = (140114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140114
    case neg =>
      by_cases h : i.val < 140127
      case pos =>
        by_cases h : i.val < 140121
        case pos =>
          by_cases h : i.val < 140118
          case pos =>
            by_cases h : i.val < 140116
            case pos =>
              have hir : i = (140115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140115
            case neg =>
              by_cases h : i.val < 140117
              case pos =>
                have hir : i = (140116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140116
              case neg =>
                have hir : i = (140117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140117
          case neg =>
            by_cases h : i.val < 140119
            case pos =>
              have hir : i = (140118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140118
            case neg =>
              by_cases h : i.val < 140120
              case pos =>
                have hir : i = (140119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140119
              case neg =>
                have hir : i = (140120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140120
        case neg =>
          by_cases h : i.val < 140124
          case pos =>
            by_cases h : i.val < 140122
            case pos =>
              have hir : i = (140121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140121
            case neg =>
              by_cases h : i.val < 140123
              case pos =>
                have hir : i = (140122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140122
              case neg =>
                have hir : i = (140123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140123
          case neg =>
            by_cases h : i.val < 140125
            case pos =>
              have hir : i = (140124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140124
            case neg =>
              by_cases h : i.val < 140126
              case pos =>
                have hir : i = (140125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140125
              case neg =>
                have hir : i = (140126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140126
      case neg =>
        by_cases h : i.val < 140133
        case pos =>
          by_cases h : i.val < 140130
          case pos =>
            by_cases h : i.val < 140128
            case pos =>
              have hir : i = (140127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140127
            case neg =>
              by_cases h : i.val < 140129
              case pos =>
                have hir : i = (140128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140128
              case neg =>
                have hir : i = (140129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140129
          case neg =>
            by_cases h : i.val < 140131
            case pos =>
              have hir : i = (140130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140130
            case neg =>
              by_cases h : i.val < 140132
              case pos =>
                have hir : i = (140131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140131
              case neg =>
                have hir : i = (140132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140132
        case neg =>
          by_cases h : i.val < 140136
          case pos =>
            by_cases h : i.val < 140134
            case pos =>
              have hir : i = (140133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140133
            case neg =>
              by_cases h : i.val < 140135
              case pos =>
                have hir : i = (140134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140134
              case neg =>
                have hir : i = (140135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140135
          case neg =>
            by_cases h : i.val < 140138
            case pos =>
              by_cases h : i.val < 140137
              case pos =>
                have hir : i = (140136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140136
              case neg =>
                have hir : i = (140137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140137
            case neg =>
              by_cases h : i.val < 140139
              case pos =>
                have hir : i = (140138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140138
              case neg =>
                have hir : i = (140139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I064

/-- The complete scalar relation interval [140140,140240). -/
theorem I065 (i : Fin 149155) (hlo : 140140 ≤ i.val) (hhi : i.val < 140240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 140190
  case pos =>
    by_cases h : i.val < 140165
    case pos =>
      by_cases h : i.val < 140152
      case pos =>
        by_cases h : i.val < 140146
        case pos =>
          by_cases h : i.val < 140143
          case pos =>
            by_cases h : i.val < 140141
            case pos =>
              have hir : i = (140140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140140
            case neg =>
              by_cases h : i.val < 140142
              case pos =>
                have hir : i = (140141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140141
              case neg =>
                have hir : i = (140142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140142
          case neg =>
            by_cases h : i.val < 140144
            case pos =>
              have hir : i = (140143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140143
            case neg =>
              by_cases h : i.val < 140145
              case pos =>
                have hir : i = (140144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140144
              case neg =>
                have hir : i = (140145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140145
        case neg =>
          by_cases h : i.val < 140149
          case pos =>
            by_cases h : i.val < 140147
            case pos =>
              have hir : i = (140146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140146
            case neg =>
              by_cases h : i.val < 140148
              case pos =>
                have hir : i = (140147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140147
              case neg =>
                have hir : i = (140148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140148
          case neg =>
            by_cases h : i.val < 140150
            case pos =>
              have hir : i = (140149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140149
            case neg =>
              by_cases h : i.val < 140151
              case pos =>
                have hir : i = (140150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140150
              case neg =>
                have hir : i = (140151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140151
      case neg =>
        by_cases h : i.val < 140158
        case pos =>
          by_cases h : i.val < 140155
          case pos =>
            by_cases h : i.val < 140153
            case pos =>
              have hir : i = (140152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140152
            case neg =>
              by_cases h : i.val < 140154
              case pos =>
                have hir : i = (140153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140153
              case neg =>
                have hir : i = (140154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140154
          case neg =>
            by_cases h : i.val < 140156
            case pos =>
              have hir : i = (140155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140155
            case neg =>
              by_cases h : i.val < 140157
              case pos =>
                have hir : i = (140156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140156
              case neg =>
                have hir : i = (140157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140157
        case neg =>
          by_cases h : i.val < 140161
          case pos =>
            by_cases h : i.val < 140159
            case pos =>
              have hir : i = (140158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140158
            case neg =>
              by_cases h : i.val < 140160
              case pos =>
                have hir : i = (140159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140159
              case neg =>
                have hir : i = (140160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140160
          case neg =>
            by_cases h : i.val < 140163
            case pos =>
              by_cases h : i.val < 140162
              case pos =>
                have hir : i = (140161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140161
              case neg =>
                have hir : i = (140162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140162
            case neg =>
              by_cases h : i.val < 140164
              case pos =>
                have hir : i = (140163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140163
              case neg =>
                have hir : i = (140164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140164
    case neg =>
      by_cases h : i.val < 140177
      case pos =>
        by_cases h : i.val < 140171
        case pos =>
          by_cases h : i.val < 140168
          case pos =>
            by_cases h : i.val < 140166
            case pos =>
              have hir : i = (140165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140165
            case neg =>
              by_cases h : i.val < 140167
              case pos =>
                have hir : i = (140166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140166
              case neg =>
                have hir : i = (140167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140167
          case neg =>
            by_cases h : i.val < 140169
            case pos =>
              have hir : i = (140168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140168
            case neg =>
              by_cases h : i.val < 140170
              case pos =>
                have hir : i = (140169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140169
              case neg =>
                have hir : i = (140170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140170
        case neg =>
          by_cases h : i.val < 140174
          case pos =>
            by_cases h : i.val < 140172
            case pos =>
              have hir : i = (140171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140171
            case neg =>
              by_cases h : i.val < 140173
              case pos =>
                have hir : i = (140172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140172
              case neg =>
                have hir : i = (140173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140173
          case neg =>
            by_cases h : i.val < 140175
            case pos =>
              have hir : i = (140174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140174
            case neg =>
              by_cases h : i.val < 140176
              case pos =>
                have hir : i = (140175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140175
              case neg =>
                have hir : i = (140176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140176
      case neg =>
        by_cases h : i.val < 140183
        case pos =>
          by_cases h : i.val < 140180
          case pos =>
            by_cases h : i.val < 140178
            case pos =>
              have hir : i = (140177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140177
            case neg =>
              by_cases h : i.val < 140179
              case pos =>
                have hir : i = (140178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140178
              case neg =>
                have hir : i = (140179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140179
          case neg =>
            by_cases h : i.val < 140181
            case pos =>
              have hir : i = (140180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140180
            case neg =>
              by_cases h : i.val < 140182
              case pos =>
                have hir : i = (140181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140181
              case neg =>
                have hir : i = (140182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140182
        case neg =>
          by_cases h : i.val < 140186
          case pos =>
            by_cases h : i.val < 140184
            case pos =>
              have hir : i = (140183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140183
            case neg =>
              by_cases h : i.val < 140185
              case pos =>
                have hir : i = (140184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140184
              case neg =>
                have hir : i = (140185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140185
          case neg =>
            by_cases h : i.val < 140188
            case pos =>
              by_cases h : i.val < 140187
              case pos =>
                have hir : i = (140186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140186
              case neg =>
                have hir : i = (140187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140187
            case neg =>
              by_cases h : i.val < 140189
              case pos =>
                have hir : i = (140188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140188
              case neg =>
                have hir : i = (140189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140189
  case neg =>
    by_cases h : i.val < 140215
    case pos =>
      by_cases h : i.val < 140202
      case pos =>
        by_cases h : i.val < 140196
        case pos =>
          by_cases h : i.val < 140193
          case pos =>
            by_cases h : i.val < 140191
            case pos =>
              have hir : i = (140190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140190
            case neg =>
              by_cases h : i.val < 140192
              case pos =>
                have hir : i = (140191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140191
              case neg =>
                have hir : i = (140192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140192
          case neg =>
            by_cases h : i.val < 140194
            case pos =>
              have hir : i = (140193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140193
            case neg =>
              by_cases h : i.val < 140195
              case pos =>
                have hir : i = (140194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140194
              case neg =>
                have hir : i = (140195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140195
        case neg =>
          by_cases h : i.val < 140199
          case pos =>
            by_cases h : i.val < 140197
            case pos =>
              have hir : i = (140196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140196
            case neg =>
              by_cases h : i.val < 140198
              case pos =>
                have hir : i = (140197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140197
              case neg =>
                have hir : i = (140198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140198
          case neg =>
            by_cases h : i.val < 140200
            case pos =>
              have hir : i = (140199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140199
            case neg =>
              by_cases h : i.val < 140201
              case pos =>
                have hir : i = (140200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140200
              case neg =>
                have hir : i = (140201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140201
      case neg =>
        by_cases h : i.val < 140208
        case pos =>
          by_cases h : i.val < 140205
          case pos =>
            by_cases h : i.val < 140203
            case pos =>
              have hir : i = (140202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140202
            case neg =>
              by_cases h : i.val < 140204
              case pos =>
                have hir : i = (140203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140203
              case neg =>
                have hir : i = (140204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140204
          case neg =>
            by_cases h : i.val < 140206
            case pos =>
              have hir : i = (140205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140205
            case neg =>
              by_cases h : i.val < 140207
              case pos =>
                have hir : i = (140206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140206
              case neg =>
                have hir : i = (140207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140207
        case neg =>
          by_cases h : i.val < 140211
          case pos =>
            by_cases h : i.val < 140209
            case pos =>
              have hir : i = (140208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140208
            case neg =>
              by_cases h : i.val < 140210
              case pos =>
                have hir : i = (140209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140209
              case neg =>
                have hir : i = (140210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140210
          case neg =>
            by_cases h : i.val < 140213
            case pos =>
              by_cases h : i.val < 140212
              case pos =>
                have hir : i = (140211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140211
              case neg =>
                have hir : i = (140212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140212
            case neg =>
              by_cases h : i.val < 140214
              case pos =>
                have hir : i = (140213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140213
              case neg =>
                have hir : i = (140214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140214
    case neg =>
      by_cases h : i.val < 140227
      case pos =>
        by_cases h : i.val < 140221
        case pos =>
          by_cases h : i.val < 140218
          case pos =>
            by_cases h : i.val < 140216
            case pos =>
              have hir : i = (140215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140215
            case neg =>
              by_cases h : i.val < 140217
              case pos =>
                have hir : i = (140216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140216
              case neg =>
                have hir : i = (140217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140217
          case neg =>
            by_cases h : i.val < 140219
            case pos =>
              have hir : i = (140218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140218
            case neg =>
              by_cases h : i.val < 140220
              case pos =>
                have hir : i = (140219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140219
              case neg =>
                have hir : i = (140220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140220
        case neg =>
          by_cases h : i.val < 140224
          case pos =>
            by_cases h : i.val < 140222
            case pos =>
              have hir : i = (140221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140221
            case neg =>
              by_cases h : i.val < 140223
              case pos =>
                have hir : i = (140222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140222
              case neg =>
                have hir : i = (140223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140223
          case neg =>
            by_cases h : i.val < 140225
            case pos =>
              have hir : i = (140224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140224
            case neg =>
              by_cases h : i.val < 140226
              case pos =>
                have hir : i = (140225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140225
              case neg =>
                have hir : i = (140226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140226
      case neg =>
        by_cases h : i.val < 140233
        case pos =>
          by_cases h : i.val < 140230
          case pos =>
            by_cases h : i.val < 140228
            case pos =>
              have hir : i = (140227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140227
            case neg =>
              by_cases h : i.val < 140229
              case pos =>
                have hir : i = (140228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140228
              case neg =>
                have hir : i = (140229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140229
          case neg =>
            by_cases h : i.val < 140231
            case pos =>
              have hir : i = (140230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140230
            case neg =>
              by_cases h : i.val < 140232
              case pos =>
                have hir : i = (140231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140231
              case neg =>
                have hir : i = (140232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140232
        case neg =>
          by_cases h : i.val < 140236
          case pos =>
            by_cases h : i.val < 140234
            case pos =>
              have hir : i = (140233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140233
            case neg =>
              by_cases h : i.val < 140235
              case pos =>
                have hir : i = (140234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140234
              case neg =>
                have hir : i = (140235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140235
          case neg =>
            by_cases h : i.val < 140238
            case pos =>
              by_cases h : i.val < 140237
              case pos =>
                have hir : i = (140236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140236
              case neg =>
                have hir : i = (140237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140237
            case neg =>
              by_cases h : i.val < 140239
              case pos =>
                have hir : i = (140238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140238
              case neg =>
                have hir : i = (140239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I065

/-- The complete scalar relation interval [140240,140340). -/
theorem I066 (i : Fin 149155) (hlo : 140240 ≤ i.val) (hhi : i.val < 140340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 140290
  case pos =>
    by_cases h : i.val < 140265
    case pos =>
      by_cases h : i.val < 140252
      case pos =>
        by_cases h : i.val < 140246
        case pos =>
          by_cases h : i.val < 140243
          case pos =>
            by_cases h : i.val < 140241
            case pos =>
              have hir : i = (140240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140240
            case neg =>
              by_cases h : i.val < 140242
              case pos =>
                have hir : i = (140241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140241
              case neg =>
                have hir : i = (140242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140242
          case neg =>
            by_cases h : i.val < 140244
            case pos =>
              have hir : i = (140243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140243
            case neg =>
              by_cases h : i.val < 140245
              case pos =>
                have hir : i = (140244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140244
              case neg =>
                have hir : i = (140245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140245
        case neg =>
          by_cases h : i.val < 140249
          case pos =>
            by_cases h : i.val < 140247
            case pos =>
              have hir : i = (140246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140246
            case neg =>
              by_cases h : i.val < 140248
              case pos =>
                have hir : i = (140247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140247
              case neg =>
                have hir : i = (140248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140248
          case neg =>
            by_cases h : i.val < 140250
            case pos =>
              have hir : i = (140249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140249
            case neg =>
              by_cases h : i.val < 140251
              case pos =>
                have hir : i = (140250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140250
              case neg =>
                have hir : i = (140251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140251
      case neg =>
        by_cases h : i.val < 140258
        case pos =>
          by_cases h : i.val < 140255
          case pos =>
            by_cases h : i.val < 140253
            case pos =>
              have hir : i = (140252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140252
            case neg =>
              by_cases h : i.val < 140254
              case pos =>
                have hir : i = (140253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140253
              case neg =>
                have hir : i = (140254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140254
          case neg =>
            by_cases h : i.val < 140256
            case pos =>
              have hir : i = (140255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140255
            case neg =>
              by_cases h : i.val < 140257
              case pos =>
                have hir : i = (140256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140256
              case neg =>
                have hir : i = (140257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140257
        case neg =>
          by_cases h : i.val < 140261
          case pos =>
            by_cases h : i.val < 140259
            case pos =>
              have hir : i = (140258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140258
            case neg =>
              by_cases h : i.val < 140260
              case pos =>
                have hir : i = (140259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140259
              case neg =>
                have hir : i = (140260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140260
          case neg =>
            by_cases h : i.val < 140263
            case pos =>
              by_cases h : i.val < 140262
              case pos =>
                have hir : i = (140261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140261
              case neg =>
                have hir : i = (140262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140262
            case neg =>
              by_cases h : i.val < 140264
              case pos =>
                have hir : i = (140263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140263
              case neg =>
                have hir : i = (140264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140264
    case neg =>
      by_cases h : i.val < 140277
      case pos =>
        by_cases h : i.val < 140271
        case pos =>
          by_cases h : i.val < 140268
          case pos =>
            by_cases h : i.val < 140266
            case pos =>
              have hir : i = (140265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140265
            case neg =>
              by_cases h : i.val < 140267
              case pos =>
                have hir : i = (140266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140266
              case neg =>
                have hir : i = (140267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140267
          case neg =>
            by_cases h : i.val < 140269
            case pos =>
              have hir : i = (140268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140268
            case neg =>
              by_cases h : i.val < 140270
              case pos =>
                have hir : i = (140269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140269
              case neg =>
                have hir : i = (140270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140270
        case neg =>
          by_cases h : i.val < 140274
          case pos =>
            by_cases h : i.val < 140272
            case pos =>
              have hir : i = (140271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140271
            case neg =>
              by_cases h : i.val < 140273
              case pos =>
                have hir : i = (140272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140272
              case neg =>
                have hir : i = (140273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140273
          case neg =>
            by_cases h : i.val < 140275
            case pos =>
              have hir : i = (140274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140274
            case neg =>
              by_cases h : i.val < 140276
              case pos =>
                have hir : i = (140275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140275
              case neg =>
                have hir : i = (140276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140276
      case neg =>
        by_cases h : i.val < 140283
        case pos =>
          by_cases h : i.val < 140280
          case pos =>
            by_cases h : i.val < 140278
            case pos =>
              have hir : i = (140277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140277
            case neg =>
              by_cases h : i.val < 140279
              case pos =>
                have hir : i = (140278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140278
              case neg =>
                have hir : i = (140279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140279
          case neg =>
            by_cases h : i.val < 140281
            case pos =>
              have hir : i = (140280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140280
            case neg =>
              by_cases h : i.val < 140282
              case pos =>
                have hir : i = (140281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140281
              case neg =>
                have hir : i = (140282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140282
        case neg =>
          by_cases h : i.val < 140286
          case pos =>
            by_cases h : i.val < 140284
            case pos =>
              have hir : i = (140283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140283
            case neg =>
              by_cases h : i.val < 140285
              case pos =>
                have hir : i = (140284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140284
              case neg =>
                have hir : i = (140285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140285
          case neg =>
            by_cases h : i.val < 140288
            case pos =>
              by_cases h : i.val < 140287
              case pos =>
                have hir : i = (140286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140286
              case neg =>
                have hir : i = (140287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140287
            case neg =>
              by_cases h : i.val < 140289
              case pos =>
                have hir : i = (140288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140288
              case neg =>
                have hir : i = (140289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140289
  case neg =>
    by_cases h : i.val < 140315
    case pos =>
      by_cases h : i.val < 140302
      case pos =>
        by_cases h : i.val < 140296
        case pos =>
          by_cases h : i.val < 140293
          case pos =>
            by_cases h : i.val < 140291
            case pos =>
              have hir : i = (140290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140290
            case neg =>
              by_cases h : i.val < 140292
              case pos =>
                have hir : i = (140291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140291
              case neg =>
                have hir : i = (140292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140292
          case neg =>
            by_cases h : i.val < 140294
            case pos =>
              have hir : i = (140293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140293
            case neg =>
              by_cases h : i.val < 140295
              case pos =>
                have hir : i = (140294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140294
              case neg =>
                have hir : i = (140295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140295
        case neg =>
          by_cases h : i.val < 140299
          case pos =>
            by_cases h : i.val < 140297
            case pos =>
              have hir : i = (140296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140296
            case neg =>
              by_cases h : i.val < 140298
              case pos =>
                have hir : i = (140297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140297
              case neg =>
                have hir : i = (140298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140298
          case neg =>
            by_cases h : i.val < 140300
            case pos =>
              have hir : i = (140299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140299
            case neg =>
              by_cases h : i.val < 140301
              case pos =>
                have hir : i = (140300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140300
              case neg =>
                have hir : i = (140301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140301
      case neg =>
        by_cases h : i.val < 140308
        case pos =>
          by_cases h : i.val < 140305
          case pos =>
            by_cases h : i.val < 140303
            case pos =>
              have hir : i = (140302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140302
            case neg =>
              by_cases h : i.val < 140304
              case pos =>
                have hir : i = (140303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140303
              case neg =>
                have hir : i = (140304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140304
          case neg =>
            by_cases h : i.val < 140306
            case pos =>
              have hir : i = (140305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140305
            case neg =>
              by_cases h : i.val < 140307
              case pos =>
                have hir : i = (140306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140306
              case neg =>
                have hir : i = (140307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140307
        case neg =>
          by_cases h : i.val < 140311
          case pos =>
            by_cases h : i.val < 140309
            case pos =>
              have hir : i = (140308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140308
            case neg =>
              by_cases h : i.val < 140310
              case pos =>
                have hir : i = (140309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140309
              case neg =>
                have hir : i = (140310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140310
          case neg =>
            by_cases h : i.val < 140313
            case pos =>
              by_cases h : i.val < 140312
              case pos =>
                have hir : i = (140311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140311
              case neg =>
                have hir : i = (140312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140312
            case neg =>
              by_cases h : i.val < 140314
              case pos =>
                have hir : i = (140313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140313
              case neg =>
                have hir : i = (140314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140314
    case neg =>
      by_cases h : i.val < 140327
      case pos =>
        by_cases h : i.val < 140321
        case pos =>
          by_cases h : i.val < 140318
          case pos =>
            by_cases h : i.val < 140316
            case pos =>
              have hir : i = (140315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140315
            case neg =>
              by_cases h : i.val < 140317
              case pos =>
                have hir : i = (140316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140316
              case neg =>
                have hir : i = (140317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140317
          case neg =>
            by_cases h : i.val < 140319
            case pos =>
              have hir : i = (140318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140318
            case neg =>
              by_cases h : i.val < 140320
              case pos =>
                have hir : i = (140319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140319
              case neg =>
                have hir : i = (140320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140320
        case neg =>
          by_cases h : i.val < 140324
          case pos =>
            by_cases h : i.val < 140322
            case pos =>
              have hir : i = (140321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140321
            case neg =>
              by_cases h : i.val < 140323
              case pos =>
                have hir : i = (140322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140322
              case neg =>
                have hir : i = (140323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140323
          case neg =>
            by_cases h : i.val < 140325
            case pos =>
              have hir : i = (140324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140324
            case neg =>
              by_cases h : i.val < 140326
              case pos =>
                have hir : i = (140325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140325
              case neg =>
                have hir : i = (140326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140326
      case neg =>
        by_cases h : i.val < 140333
        case pos =>
          by_cases h : i.val < 140330
          case pos =>
            by_cases h : i.val < 140328
            case pos =>
              have hir : i = (140327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140327
            case neg =>
              by_cases h : i.val < 140329
              case pos =>
                have hir : i = (140328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140328
              case neg =>
                have hir : i = (140329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140329
          case neg =>
            by_cases h : i.val < 140331
            case pos =>
              have hir : i = (140330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140330
            case neg =>
              by_cases h : i.val < 140332
              case pos =>
                have hir : i = (140331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140331
              case neg =>
                have hir : i = (140332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140332
        case neg =>
          by_cases h : i.val < 140336
          case pos =>
            by_cases h : i.val < 140334
            case pos =>
              have hir : i = (140333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140333
            case neg =>
              by_cases h : i.val < 140335
              case pos =>
                have hir : i = (140334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140334
              case neg =>
                have hir : i = (140335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140335
          case neg =>
            by_cases h : i.val < 140338
            case pos =>
              by_cases h : i.val < 140337
              case pos =>
                have hir : i = (140336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140336
              case neg =>
                have hir : i = (140337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140337
            case neg =>
              by_cases h : i.val < 140339
              case pos =>
                have hir : i = (140338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140338
              case neg =>
                have hir : i = (140339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I066

/-- The complete scalar relation interval [140340,140440). -/
theorem I067 (i : Fin 149155) (hlo : 140340 ≤ i.val) (hhi : i.val < 140440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 140390
  case pos =>
    by_cases h : i.val < 140365
    case pos =>
      by_cases h : i.val < 140352
      case pos =>
        by_cases h : i.val < 140346
        case pos =>
          by_cases h : i.val < 140343
          case pos =>
            by_cases h : i.val < 140341
            case pos =>
              have hir : i = (140340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140340
            case neg =>
              by_cases h : i.val < 140342
              case pos =>
                have hir : i = (140341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140341
              case neg =>
                have hir : i = (140342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140342
          case neg =>
            by_cases h : i.val < 140344
            case pos =>
              have hir : i = (140343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140343
            case neg =>
              by_cases h : i.val < 140345
              case pos =>
                have hir : i = (140344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140344
              case neg =>
                have hir : i = (140345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140345
        case neg =>
          by_cases h : i.val < 140349
          case pos =>
            by_cases h : i.val < 140347
            case pos =>
              have hir : i = (140346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140346
            case neg =>
              by_cases h : i.val < 140348
              case pos =>
                have hir : i = (140347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140347
              case neg =>
                have hir : i = (140348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140348
          case neg =>
            by_cases h : i.val < 140350
            case pos =>
              have hir : i = (140349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140349
            case neg =>
              by_cases h : i.val < 140351
              case pos =>
                have hir : i = (140350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140350
              case neg =>
                have hir : i = (140351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140351
      case neg =>
        by_cases h : i.val < 140358
        case pos =>
          by_cases h : i.val < 140355
          case pos =>
            by_cases h : i.val < 140353
            case pos =>
              have hir : i = (140352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140352
            case neg =>
              by_cases h : i.val < 140354
              case pos =>
                have hir : i = (140353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140353
              case neg =>
                have hir : i = (140354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140354
          case neg =>
            by_cases h : i.val < 140356
            case pos =>
              have hir : i = (140355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140355
            case neg =>
              by_cases h : i.val < 140357
              case pos =>
                have hir : i = (140356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140356
              case neg =>
                have hir : i = (140357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140357
        case neg =>
          by_cases h : i.val < 140361
          case pos =>
            by_cases h : i.val < 140359
            case pos =>
              have hir : i = (140358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140358
            case neg =>
              by_cases h : i.val < 140360
              case pos =>
                have hir : i = (140359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140359
              case neg =>
                have hir : i = (140360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140360
          case neg =>
            by_cases h : i.val < 140363
            case pos =>
              by_cases h : i.val < 140362
              case pos =>
                have hir : i = (140361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140361
              case neg =>
                have hir : i = (140362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140362
            case neg =>
              by_cases h : i.val < 140364
              case pos =>
                have hir : i = (140363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140363
              case neg =>
                have hir : i = (140364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140364
    case neg =>
      by_cases h : i.val < 140377
      case pos =>
        by_cases h : i.val < 140371
        case pos =>
          by_cases h : i.val < 140368
          case pos =>
            by_cases h : i.val < 140366
            case pos =>
              have hir : i = (140365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140365
            case neg =>
              by_cases h : i.val < 140367
              case pos =>
                have hir : i = (140366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140366
              case neg =>
                have hir : i = (140367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140367
          case neg =>
            by_cases h : i.val < 140369
            case pos =>
              have hir : i = (140368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140368
            case neg =>
              by_cases h : i.val < 140370
              case pos =>
                have hir : i = (140369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140369
              case neg =>
                have hir : i = (140370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140370
        case neg =>
          by_cases h : i.val < 140374
          case pos =>
            by_cases h : i.val < 140372
            case pos =>
              have hir : i = (140371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140371
            case neg =>
              by_cases h : i.val < 140373
              case pos =>
                have hir : i = (140372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140372
              case neg =>
                have hir : i = (140373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140373
          case neg =>
            by_cases h : i.val < 140375
            case pos =>
              have hir : i = (140374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140374
            case neg =>
              by_cases h : i.val < 140376
              case pos =>
                have hir : i = (140375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140375
              case neg =>
                have hir : i = (140376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140376
      case neg =>
        by_cases h : i.val < 140383
        case pos =>
          by_cases h : i.val < 140380
          case pos =>
            by_cases h : i.val < 140378
            case pos =>
              have hir : i = (140377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140377
            case neg =>
              by_cases h : i.val < 140379
              case pos =>
                have hir : i = (140378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140378
              case neg =>
                have hir : i = (140379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140379
          case neg =>
            by_cases h : i.val < 140381
            case pos =>
              have hir : i = (140380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140380
            case neg =>
              by_cases h : i.val < 140382
              case pos =>
                have hir : i = (140381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140381
              case neg =>
                have hir : i = (140382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140382
        case neg =>
          by_cases h : i.val < 140386
          case pos =>
            by_cases h : i.val < 140384
            case pos =>
              have hir : i = (140383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140383
            case neg =>
              by_cases h : i.val < 140385
              case pos =>
                have hir : i = (140384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140384
              case neg =>
                have hir : i = (140385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140385
          case neg =>
            by_cases h : i.val < 140388
            case pos =>
              by_cases h : i.val < 140387
              case pos =>
                have hir : i = (140386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140386
              case neg =>
                have hir : i = (140387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140387
            case neg =>
              by_cases h : i.val < 140389
              case pos =>
                have hir : i = (140388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140388
              case neg =>
                have hir : i = (140389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140389
  case neg =>
    by_cases h : i.val < 140415
    case pos =>
      by_cases h : i.val < 140402
      case pos =>
        by_cases h : i.val < 140396
        case pos =>
          by_cases h : i.val < 140393
          case pos =>
            by_cases h : i.val < 140391
            case pos =>
              have hir : i = (140390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140390
            case neg =>
              by_cases h : i.val < 140392
              case pos =>
                have hir : i = (140391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140391
              case neg =>
                have hir : i = (140392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140392
          case neg =>
            by_cases h : i.val < 140394
            case pos =>
              have hir : i = (140393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140393
            case neg =>
              by_cases h : i.val < 140395
              case pos =>
                have hir : i = (140394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140394
              case neg =>
                have hir : i = (140395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140395
        case neg =>
          by_cases h : i.val < 140399
          case pos =>
            by_cases h : i.val < 140397
            case pos =>
              have hir : i = (140396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140396
            case neg =>
              by_cases h : i.val < 140398
              case pos =>
                have hir : i = (140397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140397
              case neg =>
                have hir : i = (140398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140398
          case neg =>
            by_cases h : i.val < 140400
            case pos =>
              have hir : i = (140399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140399
            case neg =>
              by_cases h : i.val < 140401
              case pos =>
                have hir : i = (140400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140400
              case neg =>
                have hir : i = (140401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140401
      case neg =>
        by_cases h : i.val < 140408
        case pos =>
          by_cases h : i.val < 140405
          case pos =>
            by_cases h : i.val < 140403
            case pos =>
              have hir : i = (140402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140402
            case neg =>
              by_cases h : i.val < 140404
              case pos =>
                have hir : i = (140403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140403
              case neg =>
                have hir : i = (140404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140404
          case neg =>
            by_cases h : i.val < 140406
            case pos =>
              have hir : i = (140405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140405
            case neg =>
              by_cases h : i.val < 140407
              case pos =>
                have hir : i = (140406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140406
              case neg =>
                have hir : i = (140407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140407
        case neg =>
          by_cases h : i.val < 140411
          case pos =>
            by_cases h : i.val < 140409
            case pos =>
              have hir : i = (140408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140408
            case neg =>
              by_cases h : i.val < 140410
              case pos =>
                have hir : i = (140409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140409
              case neg =>
                have hir : i = (140410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140410
          case neg =>
            by_cases h : i.val < 140413
            case pos =>
              by_cases h : i.val < 140412
              case pos =>
                have hir : i = (140411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140411
              case neg =>
                have hir : i = (140412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140412
            case neg =>
              by_cases h : i.val < 140414
              case pos =>
                have hir : i = (140413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140413
              case neg =>
                have hir : i = (140414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140414
    case neg =>
      by_cases h : i.val < 140427
      case pos =>
        by_cases h : i.val < 140421
        case pos =>
          by_cases h : i.val < 140418
          case pos =>
            by_cases h : i.val < 140416
            case pos =>
              have hir : i = (140415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140415
            case neg =>
              by_cases h : i.val < 140417
              case pos =>
                have hir : i = (140416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140416
              case neg =>
                have hir : i = (140417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140417
          case neg =>
            by_cases h : i.val < 140419
            case pos =>
              have hir : i = (140418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140418
            case neg =>
              by_cases h : i.val < 140420
              case pos =>
                have hir : i = (140419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140419
              case neg =>
                have hir : i = (140420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140420
        case neg =>
          by_cases h : i.val < 140424
          case pos =>
            by_cases h : i.val < 140422
            case pos =>
              have hir : i = (140421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140421
            case neg =>
              by_cases h : i.val < 140423
              case pos =>
                have hir : i = (140422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140422
              case neg =>
                have hir : i = (140423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140423
          case neg =>
            by_cases h : i.val < 140425
            case pos =>
              have hir : i = (140424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140424
            case neg =>
              by_cases h : i.val < 140426
              case pos =>
                have hir : i = (140425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140425
              case neg =>
                have hir : i = (140426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140426
      case neg =>
        by_cases h : i.val < 140433
        case pos =>
          by_cases h : i.val < 140430
          case pos =>
            by_cases h : i.val < 140428
            case pos =>
              have hir : i = (140427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140427
            case neg =>
              by_cases h : i.val < 140429
              case pos =>
                have hir : i = (140428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140428
              case neg =>
                have hir : i = (140429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140429
          case neg =>
            by_cases h : i.val < 140431
            case pos =>
              have hir : i = (140430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140430
            case neg =>
              by_cases h : i.val < 140432
              case pos =>
                have hir : i = (140431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140431
              case neg =>
                have hir : i = (140432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140432
        case neg =>
          by_cases h : i.val < 140436
          case pos =>
            by_cases h : i.val < 140434
            case pos =>
              have hir : i = (140433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140433
            case neg =>
              by_cases h : i.val < 140435
              case pos =>
                have hir : i = (140434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140434
              case neg =>
                have hir : i = (140435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140435
          case neg =>
            by_cases h : i.val < 140438
            case pos =>
              by_cases h : i.val < 140437
              case pos =>
                have hir : i = (140436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140436
              case neg =>
                have hir : i = (140437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140437
            case neg =>
              by_cases h : i.val < 140439
              case pos =>
                have hir : i = (140438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140438
              case neg =>
                have hir : i = (140439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I067

/-- The complete scalar relation interval [140440,140540). -/
theorem I068 (i : Fin 149155) (hlo : 140440 ≤ i.val) (hhi : i.val < 140540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 140490
  case pos =>
    by_cases h : i.val < 140465
    case pos =>
      by_cases h : i.val < 140452
      case pos =>
        by_cases h : i.val < 140446
        case pos =>
          by_cases h : i.val < 140443
          case pos =>
            by_cases h : i.val < 140441
            case pos =>
              have hir : i = (140440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140440
            case neg =>
              by_cases h : i.val < 140442
              case pos =>
                have hir : i = (140441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140441
              case neg =>
                have hir : i = (140442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140442
          case neg =>
            by_cases h : i.val < 140444
            case pos =>
              have hir : i = (140443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140443
            case neg =>
              by_cases h : i.val < 140445
              case pos =>
                have hir : i = (140444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140444
              case neg =>
                have hir : i = (140445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140445
        case neg =>
          by_cases h : i.val < 140449
          case pos =>
            by_cases h : i.val < 140447
            case pos =>
              have hir : i = (140446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140446
            case neg =>
              by_cases h : i.val < 140448
              case pos =>
                have hir : i = (140447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140447
              case neg =>
                have hir : i = (140448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140448
          case neg =>
            by_cases h : i.val < 140450
            case pos =>
              have hir : i = (140449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140449
            case neg =>
              by_cases h : i.val < 140451
              case pos =>
                have hir : i = (140450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140450
              case neg =>
                have hir : i = (140451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140451
      case neg =>
        by_cases h : i.val < 140458
        case pos =>
          by_cases h : i.val < 140455
          case pos =>
            by_cases h : i.val < 140453
            case pos =>
              have hir : i = (140452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140452
            case neg =>
              by_cases h : i.val < 140454
              case pos =>
                have hir : i = (140453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140453
              case neg =>
                have hir : i = (140454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140454
          case neg =>
            by_cases h : i.val < 140456
            case pos =>
              have hir : i = (140455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140455
            case neg =>
              by_cases h : i.val < 140457
              case pos =>
                have hir : i = (140456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140456
              case neg =>
                have hir : i = (140457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140457
        case neg =>
          by_cases h : i.val < 140461
          case pos =>
            by_cases h : i.val < 140459
            case pos =>
              have hir : i = (140458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140458
            case neg =>
              by_cases h : i.val < 140460
              case pos =>
                have hir : i = (140459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140459
              case neg =>
                have hir : i = (140460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140460
          case neg =>
            by_cases h : i.val < 140463
            case pos =>
              by_cases h : i.val < 140462
              case pos =>
                have hir : i = (140461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140461
              case neg =>
                have hir : i = (140462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140462
            case neg =>
              by_cases h : i.val < 140464
              case pos =>
                have hir : i = (140463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140463
              case neg =>
                have hir : i = (140464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140464
    case neg =>
      by_cases h : i.val < 140477
      case pos =>
        by_cases h : i.val < 140471
        case pos =>
          by_cases h : i.val < 140468
          case pos =>
            by_cases h : i.val < 140466
            case pos =>
              have hir : i = (140465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140465
            case neg =>
              by_cases h : i.val < 140467
              case pos =>
                have hir : i = (140466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140466
              case neg =>
                have hir : i = (140467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140467
          case neg =>
            by_cases h : i.val < 140469
            case pos =>
              have hir : i = (140468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140468
            case neg =>
              by_cases h : i.val < 140470
              case pos =>
                have hir : i = (140469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140469
              case neg =>
                have hir : i = (140470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140470
        case neg =>
          by_cases h : i.val < 140474
          case pos =>
            by_cases h : i.val < 140472
            case pos =>
              have hir : i = (140471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140471
            case neg =>
              by_cases h : i.val < 140473
              case pos =>
                have hir : i = (140472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140472
              case neg =>
                have hir : i = (140473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140473
          case neg =>
            by_cases h : i.val < 140475
            case pos =>
              have hir : i = (140474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140474
            case neg =>
              by_cases h : i.val < 140476
              case pos =>
                have hir : i = (140475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140475
              case neg =>
                have hir : i = (140476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140476
      case neg =>
        by_cases h : i.val < 140483
        case pos =>
          by_cases h : i.val < 140480
          case pos =>
            by_cases h : i.val < 140478
            case pos =>
              have hir : i = (140477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140477
            case neg =>
              by_cases h : i.val < 140479
              case pos =>
                have hir : i = (140478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140478
              case neg =>
                have hir : i = (140479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140479
          case neg =>
            by_cases h : i.val < 140481
            case pos =>
              have hir : i = (140480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140480
            case neg =>
              by_cases h : i.val < 140482
              case pos =>
                have hir : i = (140481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140481
              case neg =>
                have hir : i = (140482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140482
        case neg =>
          by_cases h : i.val < 140486
          case pos =>
            by_cases h : i.val < 140484
            case pos =>
              have hir : i = (140483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140483
            case neg =>
              by_cases h : i.val < 140485
              case pos =>
                have hir : i = (140484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140484
              case neg =>
                have hir : i = (140485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140485
          case neg =>
            by_cases h : i.val < 140488
            case pos =>
              by_cases h : i.val < 140487
              case pos =>
                have hir : i = (140486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140486
              case neg =>
                have hir : i = (140487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140487
            case neg =>
              by_cases h : i.val < 140489
              case pos =>
                have hir : i = (140488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140488
              case neg =>
                have hir : i = (140489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140489
  case neg =>
    by_cases h : i.val < 140515
    case pos =>
      by_cases h : i.val < 140502
      case pos =>
        by_cases h : i.val < 140496
        case pos =>
          by_cases h : i.val < 140493
          case pos =>
            by_cases h : i.val < 140491
            case pos =>
              have hir : i = (140490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140490
            case neg =>
              by_cases h : i.val < 140492
              case pos =>
                have hir : i = (140491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140491
              case neg =>
                have hir : i = (140492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140492
          case neg =>
            by_cases h : i.val < 140494
            case pos =>
              have hir : i = (140493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140493
            case neg =>
              by_cases h : i.val < 140495
              case pos =>
                have hir : i = (140494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140494
              case neg =>
                have hir : i = (140495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140495
        case neg =>
          by_cases h : i.val < 140499
          case pos =>
            by_cases h : i.val < 140497
            case pos =>
              have hir : i = (140496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140496
            case neg =>
              by_cases h : i.val < 140498
              case pos =>
                have hir : i = (140497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140497
              case neg =>
                have hir : i = (140498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140498
          case neg =>
            by_cases h : i.val < 140500
            case pos =>
              have hir : i = (140499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140499
            case neg =>
              by_cases h : i.val < 140501
              case pos =>
                have hir : i = (140500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140500
              case neg =>
                have hir : i = (140501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140501
      case neg =>
        by_cases h : i.val < 140508
        case pos =>
          by_cases h : i.val < 140505
          case pos =>
            by_cases h : i.val < 140503
            case pos =>
              have hir : i = (140502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140502
            case neg =>
              by_cases h : i.val < 140504
              case pos =>
                have hir : i = (140503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140503
              case neg =>
                have hir : i = (140504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140504
          case neg =>
            by_cases h : i.val < 140506
            case pos =>
              have hir : i = (140505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140505
            case neg =>
              by_cases h : i.val < 140507
              case pos =>
                have hir : i = (140506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140506
              case neg =>
                have hir : i = (140507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140507
        case neg =>
          by_cases h : i.val < 140511
          case pos =>
            by_cases h : i.val < 140509
            case pos =>
              have hir : i = (140508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140508
            case neg =>
              by_cases h : i.val < 140510
              case pos =>
                have hir : i = (140509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140509
              case neg =>
                have hir : i = (140510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140510
          case neg =>
            by_cases h : i.val < 140513
            case pos =>
              by_cases h : i.val < 140512
              case pos =>
                have hir : i = (140511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140511
              case neg =>
                have hir : i = (140512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140512
            case neg =>
              by_cases h : i.val < 140514
              case pos =>
                have hir : i = (140513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140513
              case neg =>
                have hir : i = (140514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140514
    case neg =>
      by_cases h : i.val < 140527
      case pos =>
        by_cases h : i.val < 140521
        case pos =>
          by_cases h : i.val < 140518
          case pos =>
            by_cases h : i.val < 140516
            case pos =>
              have hir : i = (140515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140515
            case neg =>
              by_cases h : i.val < 140517
              case pos =>
                have hir : i = (140516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140516
              case neg =>
                have hir : i = (140517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140517
          case neg =>
            by_cases h : i.val < 140519
            case pos =>
              have hir : i = (140518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140518
            case neg =>
              by_cases h : i.val < 140520
              case pos =>
                have hir : i = (140519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140519
              case neg =>
                have hir : i = (140520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140520
        case neg =>
          by_cases h : i.val < 140524
          case pos =>
            by_cases h : i.val < 140522
            case pos =>
              have hir : i = (140521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140521
            case neg =>
              by_cases h : i.val < 140523
              case pos =>
                have hir : i = (140522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140522
              case neg =>
                have hir : i = (140523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140523
          case neg =>
            by_cases h : i.val < 140525
            case pos =>
              have hir : i = (140524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140524
            case neg =>
              by_cases h : i.val < 140526
              case pos =>
                have hir : i = (140525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140525
              case neg =>
                have hir : i = (140526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140526
      case neg =>
        by_cases h : i.val < 140533
        case pos =>
          by_cases h : i.val < 140530
          case pos =>
            by_cases h : i.val < 140528
            case pos =>
              have hir : i = (140527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140527
            case neg =>
              by_cases h : i.val < 140529
              case pos =>
                have hir : i = (140528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140528
              case neg =>
                have hir : i = (140529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140529
          case neg =>
            by_cases h : i.val < 140531
            case pos =>
              have hir : i = (140530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140530
            case neg =>
              by_cases h : i.val < 140532
              case pos =>
                have hir : i = (140531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140531
              case neg =>
                have hir : i = (140532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140532
        case neg =>
          by_cases h : i.val < 140536
          case pos =>
            by_cases h : i.val < 140534
            case pos =>
              have hir : i = (140533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140533
            case neg =>
              by_cases h : i.val < 140535
              case pos =>
                have hir : i = (140534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140534
              case neg =>
                have hir : i = (140535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140535
          case neg =>
            by_cases h : i.val < 140538
            case pos =>
              by_cases h : i.val < 140537
              case pos =>
                have hir : i = (140536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140536
              case neg =>
                have hir : i = (140537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140537
            case neg =>
              by_cases h : i.val < 140539
              case pos =>
                have hir : i = (140538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140538
              case neg =>
                have hir : i = (140539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I068

/-- The complete scalar relation interval [140540,140640). -/
theorem I069 (i : Fin 149155) (hlo : 140540 ≤ i.val) (hhi : i.val < 140640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 140590
  case pos =>
    by_cases h : i.val < 140565
    case pos =>
      by_cases h : i.val < 140552
      case pos =>
        by_cases h : i.val < 140546
        case pos =>
          by_cases h : i.val < 140543
          case pos =>
            by_cases h : i.val < 140541
            case pos =>
              have hir : i = (140540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140540
            case neg =>
              by_cases h : i.val < 140542
              case pos =>
                have hir : i = (140541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140541
              case neg =>
                have hir : i = (140542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140542
          case neg =>
            by_cases h : i.val < 140544
            case pos =>
              have hir : i = (140543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140543
            case neg =>
              by_cases h : i.val < 140545
              case pos =>
                have hir : i = (140544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140544
              case neg =>
                have hir : i = (140545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140545
        case neg =>
          by_cases h : i.val < 140549
          case pos =>
            by_cases h : i.val < 140547
            case pos =>
              have hir : i = (140546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140546
            case neg =>
              by_cases h : i.val < 140548
              case pos =>
                have hir : i = (140547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140547
              case neg =>
                have hir : i = (140548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140548
          case neg =>
            by_cases h : i.val < 140550
            case pos =>
              have hir : i = (140549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140549
            case neg =>
              by_cases h : i.val < 140551
              case pos =>
                have hir : i = (140550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140550
              case neg =>
                have hir : i = (140551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140551
      case neg =>
        by_cases h : i.val < 140558
        case pos =>
          by_cases h : i.val < 140555
          case pos =>
            by_cases h : i.val < 140553
            case pos =>
              have hir : i = (140552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140552
            case neg =>
              by_cases h : i.val < 140554
              case pos =>
                have hir : i = (140553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140553
              case neg =>
                have hir : i = (140554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140554
          case neg =>
            by_cases h : i.val < 140556
            case pos =>
              have hir : i = (140555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140555
            case neg =>
              by_cases h : i.val < 140557
              case pos =>
                have hir : i = (140556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140556
              case neg =>
                have hir : i = (140557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140557
        case neg =>
          by_cases h : i.val < 140561
          case pos =>
            by_cases h : i.val < 140559
            case pos =>
              have hir : i = (140558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140558
            case neg =>
              by_cases h : i.val < 140560
              case pos =>
                have hir : i = (140559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140559
              case neg =>
                have hir : i = (140560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140560
          case neg =>
            by_cases h : i.val < 140563
            case pos =>
              by_cases h : i.val < 140562
              case pos =>
                have hir : i = (140561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140561
              case neg =>
                have hir : i = (140562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140562
            case neg =>
              by_cases h : i.val < 140564
              case pos =>
                have hir : i = (140563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140563
              case neg =>
                have hir : i = (140564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140564
    case neg =>
      by_cases h : i.val < 140577
      case pos =>
        by_cases h : i.val < 140571
        case pos =>
          by_cases h : i.val < 140568
          case pos =>
            by_cases h : i.val < 140566
            case pos =>
              have hir : i = (140565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140565
            case neg =>
              by_cases h : i.val < 140567
              case pos =>
                have hir : i = (140566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140566
              case neg =>
                have hir : i = (140567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140567
          case neg =>
            by_cases h : i.val < 140569
            case pos =>
              have hir : i = (140568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140568
            case neg =>
              by_cases h : i.val < 140570
              case pos =>
                have hir : i = (140569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140569
              case neg =>
                have hir : i = (140570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140570
        case neg =>
          by_cases h : i.val < 140574
          case pos =>
            by_cases h : i.val < 140572
            case pos =>
              have hir : i = (140571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140571
            case neg =>
              by_cases h : i.val < 140573
              case pos =>
                have hir : i = (140572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140572
              case neg =>
                have hir : i = (140573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140573
          case neg =>
            by_cases h : i.val < 140575
            case pos =>
              have hir : i = (140574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140574
            case neg =>
              by_cases h : i.val < 140576
              case pos =>
                have hir : i = (140575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140575
              case neg =>
                have hir : i = (140576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140576
      case neg =>
        by_cases h : i.val < 140583
        case pos =>
          by_cases h : i.val < 140580
          case pos =>
            by_cases h : i.val < 140578
            case pos =>
              have hir : i = (140577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140577
            case neg =>
              by_cases h : i.val < 140579
              case pos =>
                have hir : i = (140578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140578
              case neg =>
                have hir : i = (140579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140579
          case neg =>
            by_cases h : i.val < 140581
            case pos =>
              have hir : i = (140580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140580
            case neg =>
              by_cases h : i.val < 140582
              case pos =>
                have hir : i = (140581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140581
              case neg =>
                have hir : i = (140582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140582
        case neg =>
          by_cases h : i.val < 140586
          case pos =>
            by_cases h : i.val < 140584
            case pos =>
              have hir : i = (140583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140583
            case neg =>
              by_cases h : i.val < 140585
              case pos =>
                have hir : i = (140584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140584
              case neg =>
                have hir : i = (140585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140585
          case neg =>
            by_cases h : i.val < 140588
            case pos =>
              by_cases h : i.val < 140587
              case pos =>
                have hir : i = (140586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140586
              case neg =>
                have hir : i = (140587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140587
            case neg =>
              by_cases h : i.val < 140589
              case pos =>
                have hir : i = (140588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140588
              case neg =>
                have hir : i = (140589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140589
  case neg =>
    by_cases h : i.val < 140615
    case pos =>
      by_cases h : i.val < 140602
      case pos =>
        by_cases h : i.val < 140596
        case pos =>
          by_cases h : i.val < 140593
          case pos =>
            by_cases h : i.val < 140591
            case pos =>
              have hir : i = (140590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140590
            case neg =>
              by_cases h : i.val < 140592
              case pos =>
                have hir : i = (140591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140591
              case neg =>
                have hir : i = (140592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140592
          case neg =>
            by_cases h : i.val < 140594
            case pos =>
              have hir : i = (140593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140593
            case neg =>
              by_cases h : i.val < 140595
              case pos =>
                have hir : i = (140594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140594
              case neg =>
                have hir : i = (140595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140595
        case neg =>
          by_cases h : i.val < 140599
          case pos =>
            by_cases h : i.val < 140597
            case pos =>
              have hir : i = (140596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140596
            case neg =>
              by_cases h : i.val < 140598
              case pos =>
                have hir : i = (140597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140597
              case neg =>
                have hir : i = (140598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140598
          case neg =>
            by_cases h : i.val < 140600
            case pos =>
              have hir : i = (140599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140599
            case neg =>
              by_cases h : i.val < 140601
              case pos =>
                have hir : i = (140600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140600
              case neg =>
                have hir : i = (140601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140601
      case neg =>
        by_cases h : i.val < 140608
        case pos =>
          by_cases h : i.val < 140605
          case pos =>
            by_cases h : i.val < 140603
            case pos =>
              have hir : i = (140602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140602
            case neg =>
              by_cases h : i.val < 140604
              case pos =>
                have hir : i = (140603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140603
              case neg =>
                have hir : i = (140604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140604
          case neg =>
            by_cases h : i.val < 140606
            case pos =>
              have hir : i = (140605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140605
            case neg =>
              by_cases h : i.val < 140607
              case pos =>
                have hir : i = (140606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140606
              case neg =>
                have hir : i = (140607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140607
        case neg =>
          by_cases h : i.val < 140611
          case pos =>
            by_cases h : i.val < 140609
            case pos =>
              have hir : i = (140608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140608
            case neg =>
              by_cases h : i.val < 140610
              case pos =>
                have hir : i = (140609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140609
              case neg =>
                have hir : i = (140610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140610
          case neg =>
            by_cases h : i.val < 140613
            case pos =>
              by_cases h : i.val < 140612
              case pos =>
                have hir : i = (140611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140611
              case neg =>
                have hir : i = (140612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140612
            case neg =>
              by_cases h : i.val < 140614
              case pos =>
                have hir : i = (140613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140613
              case neg =>
                have hir : i = (140614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140614
    case neg =>
      by_cases h : i.val < 140627
      case pos =>
        by_cases h : i.val < 140621
        case pos =>
          by_cases h : i.val < 140618
          case pos =>
            by_cases h : i.val < 140616
            case pos =>
              have hir : i = (140615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140615
            case neg =>
              by_cases h : i.val < 140617
              case pos =>
                have hir : i = (140616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140616
              case neg =>
                have hir : i = (140617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140617
          case neg =>
            by_cases h : i.val < 140619
            case pos =>
              have hir : i = (140618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140618
            case neg =>
              by_cases h : i.val < 140620
              case pos =>
                have hir : i = (140619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140619
              case neg =>
                have hir : i = (140620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140620
        case neg =>
          by_cases h : i.val < 140624
          case pos =>
            by_cases h : i.val < 140622
            case pos =>
              have hir : i = (140621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140621
            case neg =>
              by_cases h : i.val < 140623
              case pos =>
                have hir : i = (140622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140622
              case neg =>
                have hir : i = (140623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140623
          case neg =>
            by_cases h : i.val < 140625
            case pos =>
              have hir : i = (140624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140624
            case neg =>
              by_cases h : i.val < 140626
              case pos =>
                have hir : i = (140625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140625
              case neg =>
                have hir : i = (140626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140626
      case neg =>
        by_cases h : i.val < 140633
        case pos =>
          by_cases h : i.val < 140630
          case pos =>
            by_cases h : i.val < 140628
            case pos =>
              have hir : i = (140627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140627
            case neg =>
              by_cases h : i.val < 140629
              case pos =>
                have hir : i = (140628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140628
              case neg =>
                have hir : i = (140629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140629
          case neg =>
            by_cases h : i.val < 140631
            case pos =>
              have hir : i = (140630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140630
            case neg =>
              by_cases h : i.val < 140632
              case pos =>
                have hir : i = (140631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140631
              case neg =>
                have hir : i = (140632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140632
        case neg =>
          by_cases h : i.val < 140636
          case pos =>
            by_cases h : i.val < 140634
            case pos =>
              have hir : i = (140633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140633
            case neg =>
              by_cases h : i.val < 140635
              case pos =>
                have hir : i = (140634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140634
              case neg =>
                have hir : i = (140635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140635
          case neg =>
            by_cases h : i.val < 140638
            case pos =>
              by_cases h : i.val < 140637
              case pos =>
                have hir : i = (140636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140636
              case neg =>
                have hir : i = (140637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140637
            case neg =>
              by_cases h : i.val < 140639
              case pos =>
                have hir : i = (140638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140638
              case neg =>
                have hir : i = (140639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I069

end Elkies28.K28ScalarFactorization.Intervals
