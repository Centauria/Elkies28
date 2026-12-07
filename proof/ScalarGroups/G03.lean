import ScalarRows.H029
import ScalarRows.H030
import ScalarRows.H031
import ScalarRows.H032
import ScalarRows.H033
import ScalarRows.H034
import ScalarRows.H035
import ScalarRows.H036
import ScalarRows.H037
import ScalarRows.H038
import ScalarRows.H039

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [136640,136740). -/
theorem I030 (i : Fin 149155) (hlo : 136640 ≤ i.val) (hhi : i.val < 136740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 136690
  case pos =>
    by_cases h : i.val < 136665
    case pos =>
      by_cases h : i.val < 136652
      case pos =>
        by_cases h : i.val < 136646
        case pos =>
          by_cases h : i.val < 136643
          case pos =>
            by_cases h : i.val < 136641
            case pos =>
              have hir : i = (136640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136640
            case neg =>
              by_cases h : i.val < 136642
              case pos =>
                have hir : i = (136641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136641
              case neg =>
                have hir : i = (136642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136642
          case neg =>
            by_cases h : i.val < 136644
            case pos =>
              have hir : i = (136643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136643
            case neg =>
              by_cases h : i.val < 136645
              case pos =>
                have hir : i = (136644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136644
              case neg =>
                have hir : i = (136645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136645
        case neg =>
          by_cases h : i.val < 136649
          case pos =>
            by_cases h : i.val < 136647
            case pos =>
              have hir : i = (136646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136646
            case neg =>
              by_cases h : i.val < 136648
              case pos =>
                have hir : i = (136647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136647
              case neg =>
                have hir : i = (136648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136648
          case neg =>
            by_cases h : i.val < 136650
            case pos =>
              have hir : i = (136649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136649
            case neg =>
              by_cases h : i.val < 136651
              case pos =>
                have hir : i = (136650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136650
              case neg =>
                have hir : i = (136651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136651
      case neg =>
        by_cases h : i.val < 136658
        case pos =>
          by_cases h : i.val < 136655
          case pos =>
            by_cases h : i.val < 136653
            case pos =>
              have hir : i = (136652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136652
            case neg =>
              by_cases h : i.val < 136654
              case pos =>
                have hir : i = (136653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136653
              case neg =>
                have hir : i = (136654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136654
          case neg =>
            by_cases h : i.val < 136656
            case pos =>
              have hir : i = (136655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136655
            case neg =>
              by_cases h : i.val < 136657
              case pos =>
                have hir : i = (136656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136656
              case neg =>
                have hir : i = (136657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136657
        case neg =>
          by_cases h : i.val < 136661
          case pos =>
            by_cases h : i.val < 136659
            case pos =>
              have hir : i = (136658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136658
            case neg =>
              by_cases h : i.val < 136660
              case pos =>
                have hir : i = (136659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136659
              case neg =>
                have hir : i = (136660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136660
          case neg =>
            by_cases h : i.val < 136663
            case pos =>
              by_cases h : i.val < 136662
              case pos =>
                have hir : i = (136661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136661
              case neg =>
                have hir : i = (136662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136662
            case neg =>
              by_cases h : i.val < 136664
              case pos =>
                have hir : i = (136663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136663
              case neg =>
                have hir : i = (136664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136664
    case neg =>
      by_cases h : i.val < 136677
      case pos =>
        by_cases h : i.val < 136671
        case pos =>
          by_cases h : i.val < 136668
          case pos =>
            by_cases h : i.val < 136666
            case pos =>
              have hir : i = (136665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136665
            case neg =>
              by_cases h : i.val < 136667
              case pos =>
                have hir : i = (136666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136666
              case neg =>
                have hir : i = (136667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136667
          case neg =>
            by_cases h : i.val < 136669
            case pos =>
              have hir : i = (136668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136668
            case neg =>
              by_cases h : i.val < 136670
              case pos =>
                have hir : i = (136669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136669
              case neg =>
                have hir : i = (136670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136670
        case neg =>
          by_cases h : i.val < 136674
          case pos =>
            by_cases h : i.val < 136672
            case pos =>
              have hir : i = (136671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136671
            case neg =>
              by_cases h : i.val < 136673
              case pos =>
                have hir : i = (136672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136672
              case neg =>
                have hir : i = (136673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136673
          case neg =>
            by_cases h : i.val < 136675
            case pos =>
              have hir : i = (136674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136674
            case neg =>
              by_cases h : i.val < 136676
              case pos =>
                have hir : i = (136675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136675
              case neg =>
                have hir : i = (136676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136676
      case neg =>
        by_cases h : i.val < 136683
        case pos =>
          by_cases h : i.val < 136680
          case pos =>
            by_cases h : i.val < 136678
            case pos =>
              have hir : i = (136677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136677
            case neg =>
              by_cases h : i.val < 136679
              case pos =>
                have hir : i = (136678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136678
              case neg =>
                have hir : i = (136679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136679
          case neg =>
            by_cases h : i.val < 136681
            case pos =>
              have hir : i = (136680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136680
            case neg =>
              by_cases h : i.val < 136682
              case pos =>
                have hir : i = (136681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136681
              case neg =>
                have hir : i = (136682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136682
        case neg =>
          by_cases h : i.val < 136686
          case pos =>
            by_cases h : i.val < 136684
            case pos =>
              have hir : i = (136683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136683
            case neg =>
              by_cases h : i.val < 136685
              case pos =>
                have hir : i = (136684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136684
              case neg =>
                have hir : i = (136685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136685
          case neg =>
            by_cases h : i.val < 136688
            case pos =>
              by_cases h : i.val < 136687
              case pos =>
                have hir : i = (136686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136686
              case neg =>
                have hir : i = (136687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136687
            case neg =>
              by_cases h : i.val < 136689
              case pos =>
                have hir : i = (136688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136688
              case neg =>
                have hir : i = (136689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136689
  case neg =>
    by_cases h : i.val < 136715
    case pos =>
      by_cases h : i.val < 136702
      case pos =>
        by_cases h : i.val < 136696
        case pos =>
          by_cases h : i.val < 136693
          case pos =>
            by_cases h : i.val < 136691
            case pos =>
              have hir : i = (136690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136690
            case neg =>
              by_cases h : i.val < 136692
              case pos =>
                have hir : i = (136691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136691
              case neg =>
                have hir : i = (136692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136692
          case neg =>
            by_cases h : i.val < 136694
            case pos =>
              have hir : i = (136693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136693
            case neg =>
              by_cases h : i.val < 136695
              case pos =>
                have hir : i = (136694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136694
              case neg =>
                have hir : i = (136695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136695
        case neg =>
          by_cases h : i.val < 136699
          case pos =>
            by_cases h : i.val < 136697
            case pos =>
              have hir : i = (136696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136696
            case neg =>
              by_cases h : i.val < 136698
              case pos =>
                have hir : i = (136697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136697
              case neg =>
                have hir : i = (136698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136698
          case neg =>
            by_cases h : i.val < 136700
            case pos =>
              have hir : i = (136699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136699
            case neg =>
              by_cases h : i.val < 136701
              case pos =>
                have hir : i = (136700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136700
              case neg =>
                have hir : i = (136701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136701
      case neg =>
        by_cases h : i.val < 136708
        case pos =>
          by_cases h : i.val < 136705
          case pos =>
            by_cases h : i.val < 136703
            case pos =>
              have hir : i = (136702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136702
            case neg =>
              by_cases h : i.val < 136704
              case pos =>
                have hir : i = (136703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136703
              case neg =>
                have hir : i = (136704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136704
          case neg =>
            by_cases h : i.val < 136706
            case pos =>
              have hir : i = (136705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136705
            case neg =>
              by_cases h : i.val < 136707
              case pos =>
                have hir : i = (136706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136706
              case neg =>
                have hir : i = (136707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136707
        case neg =>
          by_cases h : i.val < 136711
          case pos =>
            by_cases h : i.val < 136709
            case pos =>
              have hir : i = (136708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136708
            case neg =>
              by_cases h : i.val < 136710
              case pos =>
                have hir : i = (136709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136709
              case neg =>
                have hir : i = (136710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136710
          case neg =>
            by_cases h : i.val < 136713
            case pos =>
              by_cases h : i.val < 136712
              case pos =>
                have hir : i = (136711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136711
              case neg =>
                have hir : i = (136712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136712
            case neg =>
              by_cases h : i.val < 136714
              case pos =>
                have hir : i = (136713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136713
              case neg =>
                have hir : i = (136714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136714
    case neg =>
      by_cases h : i.val < 136727
      case pos =>
        by_cases h : i.val < 136721
        case pos =>
          by_cases h : i.val < 136718
          case pos =>
            by_cases h : i.val < 136716
            case pos =>
              have hir : i = (136715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136715
            case neg =>
              by_cases h : i.val < 136717
              case pos =>
                have hir : i = (136716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136716
              case neg =>
                have hir : i = (136717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136717
          case neg =>
            by_cases h : i.val < 136719
            case pos =>
              have hir : i = (136718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136718
            case neg =>
              by_cases h : i.val < 136720
              case pos =>
                have hir : i = (136719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136719
              case neg =>
                have hir : i = (136720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136720
        case neg =>
          by_cases h : i.val < 136724
          case pos =>
            by_cases h : i.val < 136722
            case pos =>
              have hir : i = (136721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136721
            case neg =>
              by_cases h : i.val < 136723
              case pos =>
                have hir : i = (136722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136722
              case neg =>
                have hir : i = (136723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136723
          case neg =>
            by_cases h : i.val < 136725
            case pos =>
              have hir : i = (136724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136724
            case neg =>
              by_cases h : i.val < 136726
              case pos =>
                have hir : i = (136725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136725
              case neg =>
                have hir : i = (136726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136726
      case neg =>
        by_cases h : i.val < 136733
        case pos =>
          by_cases h : i.val < 136730
          case pos =>
            by_cases h : i.val < 136728
            case pos =>
              have hir : i = (136727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136727
            case neg =>
              by_cases h : i.val < 136729
              case pos =>
                have hir : i = (136728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136728
              case neg =>
                have hir : i = (136729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136729
          case neg =>
            by_cases h : i.val < 136731
            case pos =>
              have hir : i = (136730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136730
            case neg =>
              by_cases h : i.val < 136732
              case pos =>
                have hir : i = (136731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136731
              case neg =>
                have hir : i = (136732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136732
        case neg =>
          by_cases h : i.val < 136736
          case pos =>
            by_cases h : i.val < 136734
            case pos =>
              have hir : i = (136733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136733
            case neg =>
              by_cases h : i.val < 136735
              case pos =>
                have hir : i = (136734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136734
              case neg =>
                have hir : i = (136735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136735
          case neg =>
            by_cases h : i.val < 136738
            case pos =>
              by_cases h : i.val < 136737
              case pos =>
                have hir : i = (136736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136736
              case neg =>
                have hir : i = (136737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136737
            case neg =>
              by_cases h : i.val < 136739
              case pos =>
                have hir : i = (136738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136738
              case neg =>
                have hir : i = (136739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I030

/-- The complete scalar relation interval [136740,136840). -/
theorem I031 (i : Fin 149155) (hlo : 136740 ≤ i.val) (hhi : i.val < 136840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 136790
  case pos =>
    by_cases h : i.val < 136765
    case pos =>
      by_cases h : i.val < 136752
      case pos =>
        by_cases h : i.val < 136746
        case pos =>
          by_cases h : i.val < 136743
          case pos =>
            by_cases h : i.val < 136741
            case pos =>
              have hir : i = (136740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136740
            case neg =>
              by_cases h : i.val < 136742
              case pos =>
                have hir : i = (136741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136741
              case neg =>
                have hir : i = (136742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136742
          case neg =>
            by_cases h : i.val < 136744
            case pos =>
              have hir : i = (136743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136743
            case neg =>
              by_cases h : i.val < 136745
              case pos =>
                have hir : i = (136744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136744
              case neg =>
                have hir : i = (136745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136745
        case neg =>
          by_cases h : i.val < 136749
          case pos =>
            by_cases h : i.val < 136747
            case pos =>
              have hir : i = (136746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136746
            case neg =>
              by_cases h : i.val < 136748
              case pos =>
                have hir : i = (136747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136747
              case neg =>
                have hir : i = (136748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136748
          case neg =>
            by_cases h : i.val < 136750
            case pos =>
              have hir : i = (136749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136749
            case neg =>
              by_cases h : i.val < 136751
              case pos =>
                have hir : i = (136750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136750
              case neg =>
                have hir : i = (136751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136751
      case neg =>
        by_cases h : i.val < 136758
        case pos =>
          by_cases h : i.val < 136755
          case pos =>
            by_cases h : i.val < 136753
            case pos =>
              have hir : i = (136752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136752
            case neg =>
              by_cases h : i.val < 136754
              case pos =>
                have hir : i = (136753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136753
              case neg =>
                have hir : i = (136754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136754
          case neg =>
            by_cases h : i.val < 136756
            case pos =>
              have hir : i = (136755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136755
            case neg =>
              by_cases h : i.val < 136757
              case pos =>
                have hir : i = (136756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136756
              case neg =>
                have hir : i = (136757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136757
        case neg =>
          by_cases h : i.val < 136761
          case pos =>
            by_cases h : i.val < 136759
            case pos =>
              have hir : i = (136758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136758
            case neg =>
              by_cases h : i.val < 136760
              case pos =>
                have hir : i = (136759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136759
              case neg =>
                have hir : i = (136760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136760
          case neg =>
            by_cases h : i.val < 136763
            case pos =>
              by_cases h : i.val < 136762
              case pos =>
                have hir : i = (136761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136761
              case neg =>
                have hir : i = (136762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136762
            case neg =>
              by_cases h : i.val < 136764
              case pos =>
                have hir : i = (136763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136763
              case neg =>
                have hir : i = (136764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136764
    case neg =>
      by_cases h : i.val < 136777
      case pos =>
        by_cases h : i.val < 136771
        case pos =>
          by_cases h : i.val < 136768
          case pos =>
            by_cases h : i.val < 136766
            case pos =>
              have hir : i = (136765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136765
            case neg =>
              by_cases h : i.val < 136767
              case pos =>
                have hir : i = (136766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136766
              case neg =>
                have hir : i = (136767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136767
          case neg =>
            by_cases h : i.val < 136769
            case pos =>
              have hir : i = (136768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136768
            case neg =>
              by_cases h : i.val < 136770
              case pos =>
                have hir : i = (136769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136769
              case neg =>
                have hir : i = (136770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136770
        case neg =>
          by_cases h : i.val < 136774
          case pos =>
            by_cases h : i.val < 136772
            case pos =>
              have hir : i = (136771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136771
            case neg =>
              by_cases h : i.val < 136773
              case pos =>
                have hir : i = (136772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136772
              case neg =>
                have hir : i = (136773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136773
          case neg =>
            by_cases h : i.val < 136775
            case pos =>
              have hir : i = (136774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136774
            case neg =>
              by_cases h : i.val < 136776
              case pos =>
                have hir : i = (136775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136775
              case neg =>
                have hir : i = (136776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136776
      case neg =>
        by_cases h : i.val < 136783
        case pos =>
          by_cases h : i.val < 136780
          case pos =>
            by_cases h : i.val < 136778
            case pos =>
              have hir : i = (136777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136777
            case neg =>
              by_cases h : i.val < 136779
              case pos =>
                have hir : i = (136778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136778
              case neg =>
                have hir : i = (136779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136779
          case neg =>
            by_cases h : i.val < 136781
            case pos =>
              have hir : i = (136780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136780
            case neg =>
              by_cases h : i.val < 136782
              case pos =>
                have hir : i = (136781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136781
              case neg =>
                have hir : i = (136782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136782
        case neg =>
          by_cases h : i.val < 136786
          case pos =>
            by_cases h : i.val < 136784
            case pos =>
              have hir : i = (136783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136783
            case neg =>
              by_cases h : i.val < 136785
              case pos =>
                have hir : i = (136784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136784
              case neg =>
                have hir : i = (136785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136785
          case neg =>
            by_cases h : i.val < 136788
            case pos =>
              by_cases h : i.val < 136787
              case pos =>
                have hir : i = (136786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136786
              case neg =>
                have hir : i = (136787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136787
            case neg =>
              by_cases h : i.val < 136789
              case pos =>
                have hir : i = (136788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136788
              case neg =>
                have hir : i = (136789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136789
  case neg =>
    by_cases h : i.val < 136815
    case pos =>
      by_cases h : i.val < 136802
      case pos =>
        by_cases h : i.val < 136796
        case pos =>
          by_cases h : i.val < 136793
          case pos =>
            by_cases h : i.val < 136791
            case pos =>
              have hir : i = (136790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136790
            case neg =>
              by_cases h : i.val < 136792
              case pos =>
                have hir : i = (136791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136791
              case neg =>
                have hir : i = (136792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136792
          case neg =>
            by_cases h : i.val < 136794
            case pos =>
              have hir : i = (136793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136793
            case neg =>
              by_cases h : i.val < 136795
              case pos =>
                have hir : i = (136794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136794
              case neg =>
                have hir : i = (136795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136795
        case neg =>
          by_cases h : i.val < 136799
          case pos =>
            by_cases h : i.val < 136797
            case pos =>
              have hir : i = (136796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136796
            case neg =>
              by_cases h : i.val < 136798
              case pos =>
                have hir : i = (136797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136797
              case neg =>
                have hir : i = (136798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136798
          case neg =>
            by_cases h : i.val < 136800
            case pos =>
              have hir : i = (136799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136799
            case neg =>
              by_cases h : i.val < 136801
              case pos =>
                have hir : i = (136800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136800
              case neg =>
                have hir : i = (136801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136801
      case neg =>
        by_cases h : i.val < 136808
        case pos =>
          by_cases h : i.val < 136805
          case pos =>
            by_cases h : i.val < 136803
            case pos =>
              have hir : i = (136802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136802
            case neg =>
              by_cases h : i.val < 136804
              case pos =>
                have hir : i = (136803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136803
              case neg =>
                have hir : i = (136804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136804
          case neg =>
            by_cases h : i.val < 136806
            case pos =>
              have hir : i = (136805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136805
            case neg =>
              by_cases h : i.val < 136807
              case pos =>
                have hir : i = (136806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136806
              case neg =>
                have hir : i = (136807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136807
        case neg =>
          by_cases h : i.val < 136811
          case pos =>
            by_cases h : i.val < 136809
            case pos =>
              have hir : i = (136808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136808
            case neg =>
              by_cases h : i.val < 136810
              case pos =>
                have hir : i = (136809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136809
              case neg =>
                have hir : i = (136810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136810
          case neg =>
            by_cases h : i.val < 136813
            case pos =>
              by_cases h : i.val < 136812
              case pos =>
                have hir : i = (136811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136811
              case neg =>
                have hir : i = (136812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136812
            case neg =>
              by_cases h : i.val < 136814
              case pos =>
                have hir : i = (136813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136813
              case neg =>
                have hir : i = (136814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136814
    case neg =>
      by_cases h : i.val < 136827
      case pos =>
        by_cases h : i.val < 136821
        case pos =>
          by_cases h : i.val < 136818
          case pos =>
            by_cases h : i.val < 136816
            case pos =>
              have hir : i = (136815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136815
            case neg =>
              by_cases h : i.val < 136817
              case pos =>
                have hir : i = (136816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136816
              case neg =>
                have hir : i = (136817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136817
          case neg =>
            by_cases h : i.val < 136819
            case pos =>
              have hir : i = (136818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136818
            case neg =>
              by_cases h : i.val < 136820
              case pos =>
                have hir : i = (136819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136819
              case neg =>
                have hir : i = (136820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136820
        case neg =>
          by_cases h : i.val < 136824
          case pos =>
            by_cases h : i.val < 136822
            case pos =>
              have hir : i = (136821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136821
            case neg =>
              by_cases h : i.val < 136823
              case pos =>
                have hir : i = (136822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136822
              case neg =>
                have hir : i = (136823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136823
          case neg =>
            by_cases h : i.val < 136825
            case pos =>
              have hir : i = (136824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136824
            case neg =>
              by_cases h : i.val < 136826
              case pos =>
                have hir : i = (136825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136825
              case neg =>
                have hir : i = (136826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136826
      case neg =>
        by_cases h : i.val < 136833
        case pos =>
          by_cases h : i.val < 136830
          case pos =>
            by_cases h : i.val < 136828
            case pos =>
              have hir : i = (136827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136827
            case neg =>
              by_cases h : i.val < 136829
              case pos =>
                have hir : i = (136828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136828
              case neg =>
                have hir : i = (136829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136829
          case neg =>
            by_cases h : i.val < 136831
            case pos =>
              have hir : i = (136830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136830
            case neg =>
              by_cases h : i.val < 136832
              case pos =>
                have hir : i = (136831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136831
              case neg =>
                have hir : i = (136832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136832
        case neg =>
          by_cases h : i.val < 136836
          case pos =>
            by_cases h : i.val < 136834
            case pos =>
              have hir : i = (136833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136833
            case neg =>
              by_cases h : i.val < 136835
              case pos =>
                have hir : i = (136834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136834
              case neg =>
                have hir : i = (136835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136835
          case neg =>
            by_cases h : i.val < 136838
            case pos =>
              by_cases h : i.val < 136837
              case pos =>
                have hir : i = (136836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136836
              case neg =>
                have hir : i = (136837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136837
            case neg =>
              by_cases h : i.val < 136839
              case pos =>
                have hir : i = (136838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136838
              case neg =>
                have hir : i = (136839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I031

/-- The complete scalar relation interval [136840,136940). -/
theorem I032 (i : Fin 149155) (hlo : 136840 ≤ i.val) (hhi : i.val < 136940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 136890
  case pos =>
    by_cases h : i.val < 136865
    case pos =>
      by_cases h : i.val < 136852
      case pos =>
        by_cases h : i.val < 136846
        case pos =>
          by_cases h : i.val < 136843
          case pos =>
            by_cases h : i.val < 136841
            case pos =>
              have hir : i = (136840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136840
            case neg =>
              by_cases h : i.val < 136842
              case pos =>
                have hir : i = (136841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136841
              case neg =>
                have hir : i = (136842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136842
          case neg =>
            by_cases h : i.val < 136844
            case pos =>
              have hir : i = (136843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136843
            case neg =>
              by_cases h : i.val < 136845
              case pos =>
                have hir : i = (136844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136844
              case neg =>
                have hir : i = (136845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136845
        case neg =>
          by_cases h : i.val < 136849
          case pos =>
            by_cases h : i.val < 136847
            case pos =>
              have hir : i = (136846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136846
            case neg =>
              by_cases h : i.val < 136848
              case pos =>
                have hir : i = (136847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136847
              case neg =>
                have hir : i = (136848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136848
          case neg =>
            by_cases h : i.val < 136850
            case pos =>
              have hir : i = (136849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136849
            case neg =>
              by_cases h : i.val < 136851
              case pos =>
                have hir : i = (136850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136850
              case neg =>
                have hir : i = (136851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136851
      case neg =>
        by_cases h : i.val < 136858
        case pos =>
          by_cases h : i.val < 136855
          case pos =>
            by_cases h : i.val < 136853
            case pos =>
              have hir : i = (136852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136852
            case neg =>
              by_cases h : i.val < 136854
              case pos =>
                have hir : i = (136853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136853
              case neg =>
                have hir : i = (136854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136854
          case neg =>
            by_cases h : i.val < 136856
            case pos =>
              have hir : i = (136855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136855
            case neg =>
              by_cases h : i.val < 136857
              case pos =>
                have hir : i = (136856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136856
              case neg =>
                have hir : i = (136857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136857
        case neg =>
          by_cases h : i.val < 136861
          case pos =>
            by_cases h : i.val < 136859
            case pos =>
              have hir : i = (136858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136858
            case neg =>
              by_cases h : i.val < 136860
              case pos =>
                have hir : i = (136859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136859
              case neg =>
                have hir : i = (136860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136860
          case neg =>
            by_cases h : i.val < 136863
            case pos =>
              by_cases h : i.val < 136862
              case pos =>
                have hir : i = (136861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136861
              case neg =>
                have hir : i = (136862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136862
            case neg =>
              by_cases h : i.val < 136864
              case pos =>
                have hir : i = (136863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136863
              case neg =>
                have hir : i = (136864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136864
    case neg =>
      by_cases h : i.val < 136877
      case pos =>
        by_cases h : i.val < 136871
        case pos =>
          by_cases h : i.val < 136868
          case pos =>
            by_cases h : i.val < 136866
            case pos =>
              have hir : i = (136865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136865
            case neg =>
              by_cases h : i.val < 136867
              case pos =>
                have hir : i = (136866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136866
              case neg =>
                have hir : i = (136867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136867
          case neg =>
            by_cases h : i.val < 136869
            case pos =>
              have hir : i = (136868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136868
            case neg =>
              by_cases h : i.val < 136870
              case pos =>
                have hir : i = (136869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136869
              case neg =>
                have hir : i = (136870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136870
        case neg =>
          by_cases h : i.val < 136874
          case pos =>
            by_cases h : i.val < 136872
            case pos =>
              have hir : i = (136871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136871
            case neg =>
              by_cases h : i.val < 136873
              case pos =>
                have hir : i = (136872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136872
              case neg =>
                have hir : i = (136873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136873
          case neg =>
            by_cases h : i.val < 136875
            case pos =>
              have hir : i = (136874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136874
            case neg =>
              by_cases h : i.val < 136876
              case pos =>
                have hir : i = (136875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136875
              case neg =>
                have hir : i = (136876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136876
      case neg =>
        by_cases h : i.val < 136883
        case pos =>
          by_cases h : i.val < 136880
          case pos =>
            by_cases h : i.val < 136878
            case pos =>
              have hir : i = (136877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136877
            case neg =>
              by_cases h : i.val < 136879
              case pos =>
                have hir : i = (136878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136878
              case neg =>
                have hir : i = (136879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136879
          case neg =>
            by_cases h : i.val < 136881
            case pos =>
              have hir : i = (136880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136880
            case neg =>
              by_cases h : i.val < 136882
              case pos =>
                have hir : i = (136881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136881
              case neg =>
                have hir : i = (136882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136882
        case neg =>
          by_cases h : i.val < 136886
          case pos =>
            by_cases h : i.val < 136884
            case pos =>
              have hir : i = (136883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136883
            case neg =>
              by_cases h : i.val < 136885
              case pos =>
                have hir : i = (136884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136884
              case neg =>
                have hir : i = (136885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136885
          case neg =>
            by_cases h : i.val < 136888
            case pos =>
              by_cases h : i.val < 136887
              case pos =>
                have hir : i = (136886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136886
              case neg =>
                have hir : i = (136887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136887
            case neg =>
              by_cases h : i.val < 136889
              case pos =>
                have hir : i = (136888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136888
              case neg =>
                have hir : i = (136889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136889
  case neg =>
    by_cases h : i.val < 136915
    case pos =>
      by_cases h : i.val < 136902
      case pos =>
        by_cases h : i.val < 136896
        case pos =>
          by_cases h : i.val < 136893
          case pos =>
            by_cases h : i.val < 136891
            case pos =>
              have hir : i = (136890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136890
            case neg =>
              by_cases h : i.val < 136892
              case pos =>
                have hir : i = (136891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136891
              case neg =>
                have hir : i = (136892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136892
          case neg =>
            by_cases h : i.val < 136894
            case pos =>
              have hir : i = (136893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136893
            case neg =>
              by_cases h : i.val < 136895
              case pos =>
                have hir : i = (136894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136894
              case neg =>
                have hir : i = (136895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136895
        case neg =>
          by_cases h : i.val < 136899
          case pos =>
            by_cases h : i.val < 136897
            case pos =>
              have hir : i = (136896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136896
            case neg =>
              by_cases h : i.val < 136898
              case pos =>
                have hir : i = (136897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136897
              case neg =>
                have hir : i = (136898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136898
          case neg =>
            by_cases h : i.val < 136900
            case pos =>
              have hir : i = (136899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136899
            case neg =>
              by_cases h : i.val < 136901
              case pos =>
                have hir : i = (136900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136900
              case neg =>
                have hir : i = (136901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136901
      case neg =>
        by_cases h : i.val < 136908
        case pos =>
          by_cases h : i.val < 136905
          case pos =>
            by_cases h : i.val < 136903
            case pos =>
              have hir : i = (136902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136902
            case neg =>
              by_cases h : i.val < 136904
              case pos =>
                have hir : i = (136903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136903
              case neg =>
                have hir : i = (136904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136904
          case neg =>
            by_cases h : i.val < 136906
            case pos =>
              have hir : i = (136905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136905
            case neg =>
              by_cases h : i.val < 136907
              case pos =>
                have hir : i = (136906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136906
              case neg =>
                have hir : i = (136907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136907
        case neg =>
          by_cases h : i.val < 136911
          case pos =>
            by_cases h : i.val < 136909
            case pos =>
              have hir : i = (136908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136908
            case neg =>
              by_cases h : i.val < 136910
              case pos =>
                have hir : i = (136909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136909
              case neg =>
                have hir : i = (136910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136910
          case neg =>
            by_cases h : i.val < 136913
            case pos =>
              by_cases h : i.val < 136912
              case pos =>
                have hir : i = (136911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136911
              case neg =>
                have hir : i = (136912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136912
            case neg =>
              by_cases h : i.val < 136914
              case pos =>
                have hir : i = (136913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136913
              case neg =>
                have hir : i = (136914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136914
    case neg =>
      by_cases h : i.val < 136927
      case pos =>
        by_cases h : i.val < 136921
        case pos =>
          by_cases h : i.val < 136918
          case pos =>
            by_cases h : i.val < 136916
            case pos =>
              have hir : i = (136915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136915
            case neg =>
              by_cases h : i.val < 136917
              case pos =>
                have hir : i = (136916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136916
              case neg =>
                have hir : i = (136917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136917
          case neg =>
            by_cases h : i.val < 136919
            case pos =>
              have hir : i = (136918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136918
            case neg =>
              by_cases h : i.val < 136920
              case pos =>
                have hir : i = (136919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136919
              case neg =>
                have hir : i = (136920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136920
        case neg =>
          by_cases h : i.val < 136924
          case pos =>
            by_cases h : i.val < 136922
            case pos =>
              have hir : i = (136921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136921
            case neg =>
              by_cases h : i.val < 136923
              case pos =>
                have hir : i = (136922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136922
              case neg =>
                have hir : i = (136923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136923
          case neg =>
            by_cases h : i.val < 136925
            case pos =>
              have hir : i = (136924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136924
            case neg =>
              by_cases h : i.val < 136926
              case pos =>
                have hir : i = (136925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136925
              case neg =>
                have hir : i = (136926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136926
      case neg =>
        by_cases h : i.val < 136933
        case pos =>
          by_cases h : i.val < 136930
          case pos =>
            by_cases h : i.val < 136928
            case pos =>
              have hir : i = (136927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136927
            case neg =>
              by_cases h : i.val < 136929
              case pos =>
                have hir : i = (136928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136928
              case neg =>
                have hir : i = (136929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136929
          case neg =>
            by_cases h : i.val < 136931
            case pos =>
              have hir : i = (136930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136930
            case neg =>
              by_cases h : i.val < 136932
              case pos =>
                have hir : i = (136931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136931
              case neg =>
                have hir : i = (136932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136932
        case neg =>
          by_cases h : i.val < 136936
          case pos =>
            by_cases h : i.val < 136934
            case pos =>
              have hir : i = (136933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136933
            case neg =>
              by_cases h : i.val < 136935
              case pos =>
                have hir : i = (136934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136934
              case neg =>
                have hir : i = (136935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136935
          case neg =>
            by_cases h : i.val < 136938
            case pos =>
              by_cases h : i.val < 136937
              case pos =>
                have hir : i = (136936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136936
              case neg =>
                have hir : i = (136937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136937
            case neg =>
              by_cases h : i.val < 136939
              case pos =>
                have hir : i = (136938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136938
              case neg =>
                have hir : i = (136939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I032

/-- The complete scalar relation interval [136940,137040). -/
theorem I033 (i : Fin 149155) (hlo : 136940 ≤ i.val) (hhi : i.val < 137040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 136990
  case pos =>
    by_cases h : i.val < 136965
    case pos =>
      by_cases h : i.val < 136952
      case pos =>
        by_cases h : i.val < 136946
        case pos =>
          by_cases h : i.val < 136943
          case pos =>
            by_cases h : i.val < 136941
            case pos =>
              have hir : i = (136940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136940
            case neg =>
              by_cases h : i.val < 136942
              case pos =>
                have hir : i = (136941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136941
              case neg =>
                have hir : i = (136942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136942
          case neg =>
            by_cases h : i.val < 136944
            case pos =>
              have hir : i = (136943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136943
            case neg =>
              by_cases h : i.val < 136945
              case pos =>
                have hir : i = (136944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136944
              case neg =>
                have hir : i = (136945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136945
        case neg =>
          by_cases h : i.val < 136949
          case pos =>
            by_cases h : i.val < 136947
            case pos =>
              have hir : i = (136946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136946
            case neg =>
              by_cases h : i.val < 136948
              case pos =>
                have hir : i = (136947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136947
              case neg =>
                have hir : i = (136948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136948
          case neg =>
            by_cases h : i.val < 136950
            case pos =>
              have hir : i = (136949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136949
            case neg =>
              by_cases h : i.val < 136951
              case pos =>
                have hir : i = (136950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136950
              case neg =>
                have hir : i = (136951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136951
      case neg =>
        by_cases h : i.val < 136958
        case pos =>
          by_cases h : i.val < 136955
          case pos =>
            by_cases h : i.val < 136953
            case pos =>
              have hir : i = (136952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136952
            case neg =>
              by_cases h : i.val < 136954
              case pos =>
                have hir : i = (136953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136953
              case neg =>
                have hir : i = (136954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136954
          case neg =>
            by_cases h : i.val < 136956
            case pos =>
              have hir : i = (136955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136955
            case neg =>
              by_cases h : i.val < 136957
              case pos =>
                have hir : i = (136956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136956
              case neg =>
                have hir : i = (136957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136957
        case neg =>
          by_cases h : i.val < 136961
          case pos =>
            by_cases h : i.val < 136959
            case pos =>
              have hir : i = (136958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136958
            case neg =>
              by_cases h : i.val < 136960
              case pos =>
                have hir : i = (136959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136959
              case neg =>
                have hir : i = (136960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136960
          case neg =>
            by_cases h : i.val < 136963
            case pos =>
              by_cases h : i.val < 136962
              case pos =>
                have hir : i = (136961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136961
              case neg =>
                have hir : i = (136962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136962
            case neg =>
              by_cases h : i.val < 136964
              case pos =>
                have hir : i = (136963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136963
              case neg =>
                have hir : i = (136964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136964
    case neg =>
      by_cases h : i.val < 136977
      case pos =>
        by_cases h : i.val < 136971
        case pos =>
          by_cases h : i.val < 136968
          case pos =>
            by_cases h : i.val < 136966
            case pos =>
              have hir : i = (136965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136965
            case neg =>
              by_cases h : i.val < 136967
              case pos =>
                have hir : i = (136966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136966
              case neg =>
                have hir : i = (136967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136967
          case neg =>
            by_cases h : i.val < 136969
            case pos =>
              have hir : i = (136968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136968
            case neg =>
              by_cases h : i.val < 136970
              case pos =>
                have hir : i = (136969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136969
              case neg =>
                have hir : i = (136970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136970
        case neg =>
          by_cases h : i.val < 136974
          case pos =>
            by_cases h : i.val < 136972
            case pos =>
              have hir : i = (136971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136971
            case neg =>
              by_cases h : i.val < 136973
              case pos =>
                have hir : i = (136972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136972
              case neg =>
                have hir : i = (136973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136973
          case neg =>
            by_cases h : i.val < 136975
            case pos =>
              have hir : i = (136974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136974
            case neg =>
              by_cases h : i.val < 136976
              case pos =>
                have hir : i = (136975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136975
              case neg =>
                have hir : i = (136976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136976
      case neg =>
        by_cases h : i.val < 136983
        case pos =>
          by_cases h : i.val < 136980
          case pos =>
            by_cases h : i.val < 136978
            case pos =>
              have hir : i = (136977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136977
            case neg =>
              by_cases h : i.val < 136979
              case pos =>
                have hir : i = (136978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136978
              case neg =>
                have hir : i = (136979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136979
          case neg =>
            by_cases h : i.val < 136981
            case pos =>
              have hir : i = (136980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136980
            case neg =>
              by_cases h : i.val < 136982
              case pos =>
                have hir : i = (136981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136981
              case neg =>
                have hir : i = (136982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136982
        case neg =>
          by_cases h : i.val < 136986
          case pos =>
            by_cases h : i.val < 136984
            case pos =>
              have hir : i = (136983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136983
            case neg =>
              by_cases h : i.val < 136985
              case pos =>
                have hir : i = (136984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136984
              case neg =>
                have hir : i = (136985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136985
          case neg =>
            by_cases h : i.val < 136988
            case pos =>
              by_cases h : i.val < 136987
              case pos =>
                have hir : i = (136986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136986
              case neg =>
                have hir : i = (136987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136987
            case neg =>
              by_cases h : i.val < 136989
              case pos =>
                have hir : i = (136988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136988
              case neg =>
                have hir : i = (136989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136989
  case neg =>
    by_cases h : i.val < 137015
    case pos =>
      by_cases h : i.val < 137002
      case pos =>
        by_cases h : i.val < 136996
        case pos =>
          by_cases h : i.val < 136993
          case pos =>
            by_cases h : i.val < 136991
            case pos =>
              have hir : i = (136990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136990
            case neg =>
              by_cases h : i.val < 136992
              case pos =>
                have hir : i = (136991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136991
              case neg =>
                have hir : i = (136992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136992
          case neg =>
            by_cases h : i.val < 136994
            case pos =>
              have hir : i = (136993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136993
            case neg =>
              by_cases h : i.val < 136995
              case pos =>
                have hir : i = (136994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136994
              case neg =>
                have hir : i = (136995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136995
        case neg =>
          by_cases h : i.val < 136999
          case pos =>
            by_cases h : i.val < 136997
            case pos =>
              have hir : i = (136996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136996
            case neg =>
              by_cases h : i.val < 136998
              case pos =>
                have hir : i = (136997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136997
              case neg =>
                have hir : i = (136998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136998
          case neg =>
            by_cases h : i.val < 137000
            case pos =>
              have hir : i = (136999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136999
            case neg =>
              by_cases h : i.val < 137001
              case pos =>
                have hir : i = (137000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137000
              case neg =>
                have hir : i = (137001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137001
      case neg =>
        by_cases h : i.val < 137008
        case pos =>
          by_cases h : i.val < 137005
          case pos =>
            by_cases h : i.val < 137003
            case pos =>
              have hir : i = (137002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137002
            case neg =>
              by_cases h : i.val < 137004
              case pos =>
                have hir : i = (137003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137003
              case neg =>
                have hir : i = (137004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137004
          case neg =>
            by_cases h : i.val < 137006
            case pos =>
              have hir : i = (137005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137005
            case neg =>
              by_cases h : i.val < 137007
              case pos =>
                have hir : i = (137006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137006
              case neg =>
                have hir : i = (137007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137007
        case neg =>
          by_cases h : i.val < 137011
          case pos =>
            by_cases h : i.val < 137009
            case pos =>
              have hir : i = (137008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137008
            case neg =>
              by_cases h : i.val < 137010
              case pos =>
                have hir : i = (137009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137009
              case neg =>
                have hir : i = (137010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137010
          case neg =>
            by_cases h : i.val < 137013
            case pos =>
              by_cases h : i.val < 137012
              case pos =>
                have hir : i = (137011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137011
              case neg =>
                have hir : i = (137012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137012
            case neg =>
              by_cases h : i.val < 137014
              case pos =>
                have hir : i = (137013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137013
              case neg =>
                have hir : i = (137014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137014
    case neg =>
      by_cases h : i.val < 137027
      case pos =>
        by_cases h : i.val < 137021
        case pos =>
          by_cases h : i.val < 137018
          case pos =>
            by_cases h : i.val < 137016
            case pos =>
              have hir : i = (137015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137015
            case neg =>
              by_cases h : i.val < 137017
              case pos =>
                have hir : i = (137016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137016
              case neg =>
                have hir : i = (137017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137017
          case neg =>
            by_cases h : i.val < 137019
            case pos =>
              have hir : i = (137018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137018
            case neg =>
              by_cases h : i.val < 137020
              case pos =>
                have hir : i = (137019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137019
              case neg =>
                have hir : i = (137020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137020
        case neg =>
          by_cases h : i.val < 137024
          case pos =>
            by_cases h : i.val < 137022
            case pos =>
              have hir : i = (137021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137021
            case neg =>
              by_cases h : i.val < 137023
              case pos =>
                have hir : i = (137022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137022
              case neg =>
                have hir : i = (137023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137023
          case neg =>
            by_cases h : i.val < 137025
            case pos =>
              have hir : i = (137024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137024
            case neg =>
              by_cases h : i.val < 137026
              case pos =>
                have hir : i = (137025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137025
              case neg =>
                have hir : i = (137026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137026
      case neg =>
        by_cases h : i.val < 137033
        case pos =>
          by_cases h : i.val < 137030
          case pos =>
            by_cases h : i.val < 137028
            case pos =>
              have hir : i = (137027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137027
            case neg =>
              by_cases h : i.val < 137029
              case pos =>
                have hir : i = (137028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137028
              case neg =>
                have hir : i = (137029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137029
          case neg =>
            by_cases h : i.val < 137031
            case pos =>
              have hir : i = (137030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137030
            case neg =>
              by_cases h : i.val < 137032
              case pos =>
                have hir : i = (137031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137031
              case neg =>
                have hir : i = (137032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137032
        case neg =>
          by_cases h : i.val < 137036
          case pos =>
            by_cases h : i.val < 137034
            case pos =>
              have hir : i = (137033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137033
            case neg =>
              by_cases h : i.val < 137035
              case pos =>
                have hir : i = (137034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137034
              case neg =>
                have hir : i = (137035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137035
          case neg =>
            by_cases h : i.val < 137038
            case pos =>
              by_cases h : i.val < 137037
              case pos =>
                have hir : i = (137036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137036
              case neg =>
                have hir : i = (137037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137037
            case neg =>
              by_cases h : i.val < 137039
              case pos =>
                have hir : i = (137038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137038
              case neg =>
                have hir : i = (137039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I033

/-- The complete scalar relation interval [137040,137140). -/
theorem I034 (i : Fin 149155) (hlo : 137040 ≤ i.val) (hhi : i.val < 137140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 137090
  case pos =>
    by_cases h : i.val < 137065
    case pos =>
      by_cases h : i.val < 137052
      case pos =>
        by_cases h : i.val < 137046
        case pos =>
          by_cases h : i.val < 137043
          case pos =>
            by_cases h : i.val < 137041
            case pos =>
              have hir : i = (137040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137040
            case neg =>
              by_cases h : i.val < 137042
              case pos =>
                have hir : i = (137041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137041
              case neg =>
                have hir : i = (137042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137042
          case neg =>
            by_cases h : i.val < 137044
            case pos =>
              have hir : i = (137043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137043
            case neg =>
              by_cases h : i.val < 137045
              case pos =>
                have hir : i = (137044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137044
              case neg =>
                have hir : i = (137045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137045
        case neg =>
          by_cases h : i.val < 137049
          case pos =>
            by_cases h : i.val < 137047
            case pos =>
              have hir : i = (137046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137046
            case neg =>
              by_cases h : i.val < 137048
              case pos =>
                have hir : i = (137047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137047
              case neg =>
                have hir : i = (137048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137048
          case neg =>
            by_cases h : i.val < 137050
            case pos =>
              have hir : i = (137049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137049
            case neg =>
              by_cases h : i.val < 137051
              case pos =>
                have hir : i = (137050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137050
              case neg =>
                have hir : i = (137051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137051
      case neg =>
        by_cases h : i.val < 137058
        case pos =>
          by_cases h : i.val < 137055
          case pos =>
            by_cases h : i.val < 137053
            case pos =>
              have hir : i = (137052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137052
            case neg =>
              by_cases h : i.val < 137054
              case pos =>
                have hir : i = (137053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137053
              case neg =>
                have hir : i = (137054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137054
          case neg =>
            by_cases h : i.val < 137056
            case pos =>
              have hir : i = (137055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137055
            case neg =>
              by_cases h : i.val < 137057
              case pos =>
                have hir : i = (137056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137056
              case neg =>
                have hir : i = (137057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137057
        case neg =>
          by_cases h : i.val < 137061
          case pos =>
            by_cases h : i.val < 137059
            case pos =>
              have hir : i = (137058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137058
            case neg =>
              by_cases h : i.val < 137060
              case pos =>
                have hir : i = (137059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137059
              case neg =>
                have hir : i = (137060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137060
          case neg =>
            by_cases h : i.val < 137063
            case pos =>
              by_cases h : i.val < 137062
              case pos =>
                have hir : i = (137061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137061
              case neg =>
                have hir : i = (137062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137062
            case neg =>
              by_cases h : i.val < 137064
              case pos =>
                have hir : i = (137063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137063
              case neg =>
                have hir : i = (137064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137064
    case neg =>
      by_cases h : i.val < 137077
      case pos =>
        by_cases h : i.val < 137071
        case pos =>
          by_cases h : i.val < 137068
          case pos =>
            by_cases h : i.val < 137066
            case pos =>
              have hir : i = (137065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137065
            case neg =>
              by_cases h : i.val < 137067
              case pos =>
                have hir : i = (137066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137066
              case neg =>
                have hir : i = (137067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137067
          case neg =>
            by_cases h : i.val < 137069
            case pos =>
              have hir : i = (137068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137068
            case neg =>
              by_cases h : i.val < 137070
              case pos =>
                have hir : i = (137069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137069
              case neg =>
                have hir : i = (137070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137070
        case neg =>
          by_cases h : i.val < 137074
          case pos =>
            by_cases h : i.val < 137072
            case pos =>
              have hir : i = (137071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137071
            case neg =>
              by_cases h : i.val < 137073
              case pos =>
                have hir : i = (137072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137072
              case neg =>
                have hir : i = (137073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137073
          case neg =>
            by_cases h : i.val < 137075
            case pos =>
              have hir : i = (137074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137074
            case neg =>
              by_cases h : i.val < 137076
              case pos =>
                have hir : i = (137075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137075
              case neg =>
                have hir : i = (137076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137076
      case neg =>
        by_cases h : i.val < 137083
        case pos =>
          by_cases h : i.val < 137080
          case pos =>
            by_cases h : i.val < 137078
            case pos =>
              have hir : i = (137077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137077
            case neg =>
              by_cases h : i.val < 137079
              case pos =>
                have hir : i = (137078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137078
              case neg =>
                have hir : i = (137079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137079
          case neg =>
            by_cases h : i.val < 137081
            case pos =>
              have hir : i = (137080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137080
            case neg =>
              by_cases h : i.val < 137082
              case pos =>
                have hir : i = (137081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137081
              case neg =>
                have hir : i = (137082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137082
        case neg =>
          by_cases h : i.val < 137086
          case pos =>
            by_cases h : i.val < 137084
            case pos =>
              have hir : i = (137083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137083
            case neg =>
              by_cases h : i.val < 137085
              case pos =>
                have hir : i = (137084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137084
              case neg =>
                have hir : i = (137085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137085
          case neg =>
            by_cases h : i.val < 137088
            case pos =>
              by_cases h : i.val < 137087
              case pos =>
                have hir : i = (137086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137086
              case neg =>
                have hir : i = (137087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137087
            case neg =>
              by_cases h : i.val < 137089
              case pos =>
                have hir : i = (137088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137088
              case neg =>
                have hir : i = (137089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137089
  case neg =>
    by_cases h : i.val < 137115
    case pos =>
      by_cases h : i.val < 137102
      case pos =>
        by_cases h : i.val < 137096
        case pos =>
          by_cases h : i.val < 137093
          case pos =>
            by_cases h : i.val < 137091
            case pos =>
              have hir : i = (137090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137090
            case neg =>
              by_cases h : i.val < 137092
              case pos =>
                have hir : i = (137091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137091
              case neg =>
                have hir : i = (137092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137092
          case neg =>
            by_cases h : i.val < 137094
            case pos =>
              have hir : i = (137093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137093
            case neg =>
              by_cases h : i.val < 137095
              case pos =>
                have hir : i = (137094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137094
              case neg =>
                have hir : i = (137095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137095
        case neg =>
          by_cases h : i.val < 137099
          case pos =>
            by_cases h : i.val < 137097
            case pos =>
              have hir : i = (137096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137096
            case neg =>
              by_cases h : i.val < 137098
              case pos =>
                have hir : i = (137097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137097
              case neg =>
                have hir : i = (137098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137098
          case neg =>
            by_cases h : i.val < 137100
            case pos =>
              have hir : i = (137099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137099
            case neg =>
              by_cases h : i.val < 137101
              case pos =>
                have hir : i = (137100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137100
              case neg =>
                have hir : i = (137101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137101
      case neg =>
        by_cases h : i.val < 137108
        case pos =>
          by_cases h : i.val < 137105
          case pos =>
            by_cases h : i.val < 137103
            case pos =>
              have hir : i = (137102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137102
            case neg =>
              by_cases h : i.val < 137104
              case pos =>
                have hir : i = (137103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137103
              case neg =>
                have hir : i = (137104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137104
          case neg =>
            by_cases h : i.val < 137106
            case pos =>
              have hir : i = (137105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137105
            case neg =>
              by_cases h : i.val < 137107
              case pos =>
                have hir : i = (137106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137106
              case neg =>
                have hir : i = (137107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137107
        case neg =>
          by_cases h : i.val < 137111
          case pos =>
            by_cases h : i.val < 137109
            case pos =>
              have hir : i = (137108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137108
            case neg =>
              by_cases h : i.val < 137110
              case pos =>
                have hir : i = (137109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137109
              case neg =>
                have hir : i = (137110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137110
          case neg =>
            by_cases h : i.val < 137113
            case pos =>
              by_cases h : i.val < 137112
              case pos =>
                have hir : i = (137111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137111
              case neg =>
                have hir : i = (137112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137112
            case neg =>
              by_cases h : i.val < 137114
              case pos =>
                have hir : i = (137113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137113
              case neg =>
                have hir : i = (137114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137114
    case neg =>
      by_cases h : i.val < 137127
      case pos =>
        by_cases h : i.val < 137121
        case pos =>
          by_cases h : i.val < 137118
          case pos =>
            by_cases h : i.val < 137116
            case pos =>
              have hir : i = (137115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137115
            case neg =>
              by_cases h : i.val < 137117
              case pos =>
                have hir : i = (137116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137116
              case neg =>
                have hir : i = (137117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137117
          case neg =>
            by_cases h : i.val < 137119
            case pos =>
              have hir : i = (137118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137118
            case neg =>
              by_cases h : i.val < 137120
              case pos =>
                have hir : i = (137119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137119
              case neg =>
                have hir : i = (137120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137120
        case neg =>
          by_cases h : i.val < 137124
          case pos =>
            by_cases h : i.val < 137122
            case pos =>
              have hir : i = (137121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137121
            case neg =>
              by_cases h : i.val < 137123
              case pos =>
                have hir : i = (137122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137122
              case neg =>
                have hir : i = (137123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137123
          case neg =>
            by_cases h : i.val < 137125
            case pos =>
              have hir : i = (137124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137124
            case neg =>
              by_cases h : i.val < 137126
              case pos =>
                have hir : i = (137125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137125
              case neg =>
                have hir : i = (137126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137126
      case neg =>
        by_cases h : i.val < 137133
        case pos =>
          by_cases h : i.val < 137130
          case pos =>
            by_cases h : i.val < 137128
            case pos =>
              have hir : i = (137127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137127
            case neg =>
              by_cases h : i.val < 137129
              case pos =>
                have hir : i = (137128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137128
              case neg =>
                have hir : i = (137129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137129
          case neg =>
            by_cases h : i.val < 137131
            case pos =>
              have hir : i = (137130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137130
            case neg =>
              by_cases h : i.val < 137132
              case pos =>
                have hir : i = (137131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137131
              case neg =>
                have hir : i = (137132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137132
        case neg =>
          by_cases h : i.val < 137136
          case pos =>
            by_cases h : i.val < 137134
            case pos =>
              have hir : i = (137133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137133
            case neg =>
              by_cases h : i.val < 137135
              case pos =>
                have hir : i = (137134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137134
              case neg =>
                have hir : i = (137135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137135
          case neg =>
            by_cases h : i.val < 137138
            case pos =>
              by_cases h : i.val < 137137
              case pos =>
                have hir : i = (137136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137136
              case neg =>
                have hir : i = (137137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137137
            case neg =>
              by_cases h : i.val < 137139
              case pos =>
                have hir : i = (137138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137138
              case neg =>
                have hir : i = (137139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I034

/-- The complete scalar relation interval [137140,137240). -/
theorem I035 (i : Fin 149155) (hlo : 137140 ≤ i.val) (hhi : i.val < 137240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 137190
  case pos =>
    by_cases h : i.val < 137165
    case pos =>
      by_cases h : i.val < 137152
      case pos =>
        by_cases h : i.val < 137146
        case pos =>
          by_cases h : i.val < 137143
          case pos =>
            by_cases h : i.val < 137141
            case pos =>
              have hir : i = (137140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137140
            case neg =>
              by_cases h : i.val < 137142
              case pos =>
                have hir : i = (137141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137141
              case neg =>
                have hir : i = (137142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137142
          case neg =>
            by_cases h : i.val < 137144
            case pos =>
              have hir : i = (137143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137143
            case neg =>
              by_cases h : i.val < 137145
              case pos =>
                have hir : i = (137144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137144
              case neg =>
                have hir : i = (137145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137145
        case neg =>
          by_cases h : i.val < 137149
          case pos =>
            by_cases h : i.val < 137147
            case pos =>
              have hir : i = (137146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137146
            case neg =>
              by_cases h : i.val < 137148
              case pos =>
                have hir : i = (137147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137147
              case neg =>
                have hir : i = (137148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137148
          case neg =>
            by_cases h : i.val < 137150
            case pos =>
              have hir : i = (137149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137149
            case neg =>
              by_cases h : i.val < 137151
              case pos =>
                have hir : i = (137150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137150
              case neg =>
                have hir : i = (137151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137151
      case neg =>
        by_cases h : i.val < 137158
        case pos =>
          by_cases h : i.val < 137155
          case pos =>
            by_cases h : i.val < 137153
            case pos =>
              have hir : i = (137152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137152
            case neg =>
              by_cases h : i.val < 137154
              case pos =>
                have hir : i = (137153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137153
              case neg =>
                have hir : i = (137154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137154
          case neg =>
            by_cases h : i.val < 137156
            case pos =>
              have hir : i = (137155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137155
            case neg =>
              by_cases h : i.val < 137157
              case pos =>
                have hir : i = (137156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137156
              case neg =>
                have hir : i = (137157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137157
        case neg =>
          by_cases h : i.val < 137161
          case pos =>
            by_cases h : i.val < 137159
            case pos =>
              have hir : i = (137158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137158
            case neg =>
              by_cases h : i.val < 137160
              case pos =>
                have hir : i = (137159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137159
              case neg =>
                have hir : i = (137160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137160
          case neg =>
            by_cases h : i.val < 137163
            case pos =>
              by_cases h : i.val < 137162
              case pos =>
                have hir : i = (137161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137161
              case neg =>
                have hir : i = (137162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137162
            case neg =>
              by_cases h : i.val < 137164
              case pos =>
                have hir : i = (137163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137163
              case neg =>
                have hir : i = (137164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137164
    case neg =>
      by_cases h : i.val < 137177
      case pos =>
        by_cases h : i.val < 137171
        case pos =>
          by_cases h : i.val < 137168
          case pos =>
            by_cases h : i.val < 137166
            case pos =>
              have hir : i = (137165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137165
            case neg =>
              by_cases h : i.val < 137167
              case pos =>
                have hir : i = (137166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137166
              case neg =>
                have hir : i = (137167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137167
          case neg =>
            by_cases h : i.val < 137169
            case pos =>
              have hir : i = (137168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137168
            case neg =>
              by_cases h : i.val < 137170
              case pos =>
                have hir : i = (137169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137169
              case neg =>
                have hir : i = (137170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137170
        case neg =>
          by_cases h : i.val < 137174
          case pos =>
            by_cases h : i.val < 137172
            case pos =>
              have hir : i = (137171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137171
            case neg =>
              by_cases h : i.val < 137173
              case pos =>
                have hir : i = (137172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137172
              case neg =>
                have hir : i = (137173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137173
          case neg =>
            by_cases h : i.val < 137175
            case pos =>
              have hir : i = (137174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137174
            case neg =>
              by_cases h : i.val < 137176
              case pos =>
                have hir : i = (137175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137175
              case neg =>
                have hir : i = (137176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137176
      case neg =>
        by_cases h : i.val < 137183
        case pos =>
          by_cases h : i.val < 137180
          case pos =>
            by_cases h : i.val < 137178
            case pos =>
              have hir : i = (137177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137177
            case neg =>
              by_cases h : i.val < 137179
              case pos =>
                have hir : i = (137178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137178
              case neg =>
                have hir : i = (137179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137179
          case neg =>
            by_cases h : i.val < 137181
            case pos =>
              have hir : i = (137180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137180
            case neg =>
              by_cases h : i.val < 137182
              case pos =>
                have hir : i = (137181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137181
              case neg =>
                have hir : i = (137182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137182
        case neg =>
          by_cases h : i.val < 137186
          case pos =>
            by_cases h : i.val < 137184
            case pos =>
              have hir : i = (137183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137183
            case neg =>
              by_cases h : i.val < 137185
              case pos =>
                have hir : i = (137184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137184
              case neg =>
                have hir : i = (137185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137185
          case neg =>
            by_cases h : i.val < 137188
            case pos =>
              by_cases h : i.val < 137187
              case pos =>
                have hir : i = (137186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137186
              case neg =>
                have hir : i = (137187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137187
            case neg =>
              by_cases h : i.val < 137189
              case pos =>
                have hir : i = (137188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137188
              case neg =>
                have hir : i = (137189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137189
  case neg =>
    by_cases h : i.val < 137215
    case pos =>
      by_cases h : i.val < 137202
      case pos =>
        by_cases h : i.val < 137196
        case pos =>
          by_cases h : i.val < 137193
          case pos =>
            by_cases h : i.val < 137191
            case pos =>
              have hir : i = (137190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137190
            case neg =>
              by_cases h : i.val < 137192
              case pos =>
                have hir : i = (137191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137191
              case neg =>
                have hir : i = (137192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137192
          case neg =>
            by_cases h : i.val < 137194
            case pos =>
              have hir : i = (137193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137193
            case neg =>
              by_cases h : i.val < 137195
              case pos =>
                have hir : i = (137194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137194
              case neg =>
                have hir : i = (137195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137195
        case neg =>
          by_cases h : i.val < 137199
          case pos =>
            by_cases h : i.val < 137197
            case pos =>
              have hir : i = (137196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137196
            case neg =>
              by_cases h : i.val < 137198
              case pos =>
                have hir : i = (137197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137197
              case neg =>
                have hir : i = (137198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137198
          case neg =>
            by_cases h : i.val < 137200
            case pos =>
              have hir : i = (137199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137199
            case neg =>
              by_cases h : i.val < 137201
              case pos =>
                have hir : i = (137200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137200
              case neg =>
                have hir : i = (137201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137201
      case neg =>
        by_cases h : i.val < 137208
        case pos =>
          by_cases h : i.val < 137205
          case pos =>
            by_cases h : i.val < 137203
            case pos =>
              have hir : i = (137202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137202
            case neg =>
              by_cases h : i.val < 137204
              case pos =>
                have hir : i = (137203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137203
              case neg =>
                have hir : i = (137204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137204
          case neg =>
            by_cases h : i.val < 137206
            case pos =>
              have hir : i = (137205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137205
            case neg =>
              by_cases h : i.val < 137207
              case pos =>
                have hir : i = (137206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137206
              case neg =>
                have hir : i = (137207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137207
        case neg =>
          by_cases h : i.val < 137211
          case pos =>
            by_cases h : i.val < 137209
            case pos =>
              have hir : i = (137208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137208
            case neg =>
              by_cases h : i.val < 137210
              case pos =>
                have hir : i = (137209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137209
              case neg =>
                have hir : i = (137210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137210
          case neg =>
            by_cases h : i.val < 137213
            case pos =>
              by_cases h : i.val < 137212
              case pos =>
                have hir : i = (137211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137211
              case neg =>
                have hir : i = (137212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137212
            case neg =>
              by_cases h : i.val < 137214
              case pos =>
                have hir : i = (137213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137213
              case neg =>
                have hir : i = (137214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137214
    case neg =>
      by_cases h : i.val < 137227
      case pos =>
        by_cases h : i.val < 137221
        case pos =>
          by_cases h : i.val < 137218
          case pos =>
            by_cases h : i.val < 137216
            case pos =>
              have hir : i = (137215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137215
            case neg =>
              by_cases h : i.val < 137217
              case pos =>
                have hir : i = (137216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137216
              case neg =>
                have hir : i = (137217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137217
          case neg =>
            by_cases h : i.val < 137219
            case pos =>
              have hir : i = (137218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137218
            case neg =>
              by_cases h : i.val < 137220
              case pos =>
                have hir : i = (137219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137219
              case neg =>
                have hir : i = (137220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137220
        case neg =>
          by_cases h : i.val < 137224
          case pos =>
            by_cases h : i.val < 137222
            case pos =>
              have hir : i = (137221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137221
            case neg =>
              by_cases h : i.val < 137223
              case pos =>
                have hir : i = (137222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137222
              case neg =>
                have hir : i = (137223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137223
          case neg =>
            by_cases h : i.val < 137225
            case pos =>
              have hir : i = (137224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137224
            case neg =>
              by_cases h : i.val < 137226
              case pos =>
                have hir : i = (137225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137225
              case neg =>
                have hir : i = (137226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137226
      case neg =>
        by_cases h : i.val < 137233
        case pos =>
          by_cases h : i.val < 137230
          case pos =>
            by_cases h : i.val < 137228
            case pos =>
              have hir : i = (137227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137227
            case neg =>
              by_cases h : i.val < 137229
              case pos =>
                have hir : i = (137228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137228
              case neg =>
                have hir : i = (137229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137229
          case neg =>
            by_cases h : i.val < 137231
            case pos =>
              have hir : i = (137230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137230
            case neg =>
              by_cases h : i.val < 137232
              case pos =>
                have hir : i = (137231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137231
              case neg =>
                have hir : i = (137232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137232
        case neg =>
          by_cases h : i.val < 137236
          case pos =>
            by_cases h : i.val < 137234
            case pos =>
              have hir : i = (137233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137233
            case neg =>
              by_cases h : i.val < 137235
              case pos =>
                have hir : i = (137234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137234
              case neg =>
                have hir : i = (137235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137235
          case neg =>
            by_cases h : i.val < 137238
            case pos =>
              by_cases h : i.val < 137237
              case pos =>
                have hir : i = (137236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137236
              case neg =>
                have hir : i = (137237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137237
            case neg =>
              by_cases h : i.val < 137239
              case pos =>
                have hir : i = (137238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137238
              case neg =>
                have hir : i = (137239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I035

/-- The complete scalar relation interval [137240,137340). -/
theorem I036 (i : Fin 149155) (hlo : 137240 ≤ i.val) (hhi : i.val < 137340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 137290
  case pos =>
    by_cases h : i.val < 137265
    case pos =>
      by_cases h : i.val < 137252
      case pos =>
        by_cases h : i.val < 137246
        case pos =>
          by_cases h : i.val < 137243
          case pos =>
            by_cases h : i.val < 137241
            case pos =>
              have hir : i = (137240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137240
            case neg =>
              by_cases h : i.val < 137242
              case pos =>
                have hir : i = (137241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137241
              case neg =>
                have hir : i = (137242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137242
          case neg =>
            by_cases h : i.val < 137244
            case pos =>
              have hir : i = (137243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137243
            case neg =>
              by_cases h : i.val < 137245
              case pos =>
                have hir : i = (137244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137244
              case neg =>
                have hir : i = (137245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137245
        case neg =>
          by_cases h : i.val < 137249
          case pos =>
            by_cases h : i.val < 137247
            case pos =>
              have hir : i = (137246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137246
            case neg =>
              by_cases h : i.val < 137248
              case pos =>
                have hir : i = (137247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137247
              case neg =>
                have hir : i = (137248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137248
          case neg =>
            by_cases h : i.val < 137250
            case pos =>
              have hir : i = (137249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137249
            case neg =>
              by_cases h : i.val < 137251
              case pos =>
                have hir : i = (137250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137250
              case neg =>
                have hir : i = (137251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137251
      case neg =>
        by_cases h : i.val < 137258
        case pos =>
          by_cases h : i.val < 137255
          case pos =>
            by_cases h : i.val < 137253
            case pos =>
              have hir : i = (137252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137252
            case neg =>
              by_cases h : i.val < 137254
              case pos =>
                have hir : i = (137253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137253
              case neg =>
                have hir : i = (137254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137254
          case neg =>
            by_cases h : i.val < 137256
            case pos =>
              have hir : i = (137255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137255
            case neg =>
              by_cases h : i.val < 137257
              case pos =>
                have hir : i = (137256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137256
              case neg =>
                have hir : i = (137257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137257
        case neg =>
          by_cases h : i.val < 137261
          case pos =>
            by_cases h : i.val < 137259
            case pos =>
              have hir : i = (137258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137258
            case neg =>
              by_cases h : i.val < 137260
              case pos =>
                have hir : i = (137259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137259
              case neg =>
                have hir : i = (137260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137260
          case neg =>
            by_cases h : i.val < 137263
            case pos =>
              by_cases h : i.val < 137262
              case pos =>
                have hir : i = (137261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137261
              case neg =>
                have hir : i = (137262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137262
            case neg =>
              by_cases h : i.val < 137264
              case pos =>
                have hir : i = (137263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137263
              case neg =>
                have hir : i = (137264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137264
    case neg =>
      by_cases h : i.val < 137277
      case pos =>
        by_cases h : i.val < 137271
        case pos =>
          by_cases h : i.val < 137268
          case pos =>
            by_cases h : i.val < 137266
            case pos =>
              have hir : i = (137265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137265
            case neg =>
              by_cases h : i.val < 137267
              case pos =>
                have hir : i = (137266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137266
              case neg =>
                have hir : i = (137267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137267
          case neg =>
            by_cases h : i.val < 137269
            case pos =>
              have hir : i = (137268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137268
            case neg =>
              by_cases h : i.val < 137270
              case pos =>
                have hir : i = (137269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137269
              case neg =>
                have hir : i = (137270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137270
        case neg =>
          by_cases h : i.val < 137274
          case pos =>
            by_cases h : i.val < 137272
            case pos =>
              have hir : i = (137271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137271
            case neg =>
              by_cases h : i.val < 137273
              case pos =>
                have hir : i = (137272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137272
              case neg =>
                have hir : i = (137273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137273
          case neg =>
            by_cases h : i.val < 137275
            case pos =>
              have hir : i = (137274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137274
            case neg =>
              by_cases h : i.val < 137276
              case pos =>
                have hir : i = (137275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137275
              case neg =>
                have hir : i = (137276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137276
      case neg =>
        by_cases h : i.val < 137283
        case pos =>
          by_cases h : i.val < 137280
          case pos =>
            by_cases h : i.val < 137278
            case pos =>
              have hir : i = (137277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137277
            case neg =>
              by_cases h : i.val < 137279
              case pos =>
                have hir : i = (137278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137278
              case neg =>
                have hir : i = (137279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137279
          case neg =>
            by_cases h : i.val < 137281
            case pos =>
              have hir : i = (137280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137280
            case neg =>
              by_cases h : i.val < 137282
              case pos =>
                have hir : i = (137281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137281
              case neg =>
                have hir : i = (137282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137282
        case neg =>
          by_cases h : i.val < 137286
          case pos =>
            by_cases h : i.val < 137284
            case pos =>
              have hir : i = (137283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137283
            case neg =>
              by_cases h : i.val < 137285
              case pos =>
                have hir : i = (137284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137284
              case neg =>
                have hir : i = (137285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137285
          case neg =>
            by_cases h : i.val < 137288
            case pos =>
              by_cases h : i.val < 137287
              case pos =>
                have hir : i = (137286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137286
              case neg =>
                have hir : i = (137287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137287
            case neg =>
              by_cases h : i.val < 137289
              case pos =>
                have hir : i = (137288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137288
              case neg =>
                have hir : i = (137289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137289
  case neg =>
    by_cases h : i.val < 137315
    case pos =>
      by_cases h : i.val < 137302
      case pos =>
        by_cases h : i.val < 137296
        case pos =>
          by_cases h : i.val < 137293
          case pos =>
            by_cases h : i.val < 137291
            case pos =>
              have hir : i = (137290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137290
            case neg =>
              by_cases h : i.val < 137292
              case pos =>
                have hir : i = (137291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137291
              case neg =>
                have hir : i = (137292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137292
          case neg =>
            by_cases h : i.val < 137294
            case pos =>
              have hir : i = (137293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137293
            case neg =>
              by_cases h : i.val < 137295
              case pos =>
                have hir : i = (137294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137294
              case neg =>
                have hir : i = (137295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137295
        case neg =>
          by_cases h : i.val < 137299
          case pos =>
            by_cases h : i.val < 137297
            case pos =>
              have hir : i = (137296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137296
            case neg =>
              by_cases h : i.val < 137298
              case pos =>
                have hir : i = (137297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137297
              case neg =>
                have hir : i = (137298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137298
          case neg =>
            by_cases h : i.val < 137300
            case pos =>
              have hir : i = (137299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137299
            case neg =>
              by_cases h : i.val < 137301
              case pos =>
                have hir : i = (137300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137300
              case neg =>
                have hir : i = (137301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137301
      case neg =>
        by_cases h : i.val < 137308
        case pos =>
          by_cases h : i.val < 137305
          case pos =>
            by_cases h : i.val < 137303
            case pos =>
              have hir : i = (137302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137302
            case neg =>
              by_cases h : i.val < 137304
              case pos =>
                have hir : i = (137303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137303
              case neg =>
                have hir : i = (137304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137304
          case neg =>
            by_cases h : i.val < 137306
            case pos =>
              have hir : i = (137305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137305
            case neg =>
              by_cases h : i.val < 137307
              case pos =>
                have hir : i = (137306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137306
              case neg =>
                have hir : i = (137307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137307
        case neg =>
          by_cases h : i.val < 137311
          case pos =>
            by_cases h : i.val < 137309
            case pos =>
              have hir : i = (137308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137308
            case neg =>
              by_cases h : i.val < 137310
              case pos =>
                have hir : i = (137309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137309
              case neg =>
                have hir : i = (137310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137310
          case neg =>
            by_cases h : i.val < 137313
            case pos =>
              by_cases h : i.val < 137312
              case pos =>
                have hir : i = (137311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137311
              case neg =>
                have hir : i = (137312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137312
            case neg =>
              by_cases h : i.val < 137314
              case pos =>
                have hir : i = (137313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137313
              case neg =>
                have hir : i = (137314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137314
    case neg =>
      by_cases h : i.val < 137327
      case pos =>
        by_cases h : i.val < 137321
        case pos =>
          by_cases h : i.val < 137318
          case pos =>
            by_cases h : i.val < 137316
            case pos =>
              have hir : i = (137315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137315
            case neg =>
              by_cases h : i.val < 137317
              case pos =>
                have hir : i = (137316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137316
              case neg =>
                have hir : i = (137317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137317
          case neg =>
            by_cases h : i.val < 137319
            case pos =>
              have hir : i = (137318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137318
            case neg =>
              by_cases h : i.val < 137320
              case pos =>
                have hir : i = (137319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137319
              case neg =>
                have hir : i = (137320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137320
        case neg =>
          by_cases h : i.val < 137324
          case pos =>
            by_cases h : i.val < 137322
            case pos =>
              have hir : i = (137321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137321
            case neg =>
              by_cases h : i.val < 137323
              case pos =>
                have hir : i = (137322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137322
              case neg =>
                have hir : i = (137323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137323
          case neg =>
            by_cases h : i.val < 137325
            case pos =>
              have hir : i = (137324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137324
            case neg =>
              by_cases h : i.val < 137326
              case pos =>
                have hir : i = (137325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137325
              case neg =>
                have hir : i = (137326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137326
      case neg =>
        by_cases h : i.val < 137333
        case pos =>
          by_cases h : i.val < 137330
          case pos =>
            by_cases h : i.val < 137328
            case pos =>
              have hir : i = (137327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137327
            case neg =>
              by_cases h : i.val < 137329
              case pos =>
                have hir : i = (137328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137328
              case neg =>
                have hir : i = (137329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137329
          case neg =>
            by_cases h : i.val < 137331
            case pos =>
              have hir : i = (137330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137330
            case neg =>
              by_cases h : i.val < 137332
              case pos =>
                have hir : i = (137331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137331
              case neg =>
                have hir : i = (137332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137332
        case neg =>
          by_cases h : i.val < 137336
          case pos =>
            by_cases h : i.val < 137334
            case pos =>
              have hir : i = (137333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137333
            case neg =>
              by_cases h : i.val < 137335
              case pos =>
                have hir : i = (137334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137334
              case neg =>
                have hir : i = (137335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137335
          case neg =>
            by_cases h : i.val < 137338
            case pos =>
              by_cases h : i.val < 137337
              case pos =>
                have hir : i = (137336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137336
              case neg =>
                have hir : i = (137337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137337
            case neg =>
              by_cases h : i.val < 137339
              case pos =>
                have hir : i = (137338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137338
              case neg =>
                have hir : i = (137339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I036

/-- The complete scalar relation interval [137340,137440). -/
theorem I037 (i : Fin 149155) (hlo : 137340 ≤ i.val) (hhi : i.val < 137440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 137390
  case pos =>
    by_cases h : i.val < 137365
    case pos =>
      by_cases h : i.val < 137352
      case pos =>
        by_cases h : i.val < 137346
        case pos =>
          by_cases h : i.val < 137343
          case pos =>
            by_cases h : i.val < 137341
            case pos =>
              have hir : i = (137340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137340
            case neg =>
              by_cases h : i.val < 137342
              case pos =>
                have hir : i = (137341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137341
              case neg =>
                have hir : i = (137342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137342
          case neg =>
            by_cases h : i.val < 137344
            case pos =>
              have hir : i = (137343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137343
            case neg =>
              by_cases h : i.val < 137345
              case pos =>
                have hir : i = (137344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137344
              case neg =>
                have hir : i = (137345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137345
        case neg =>
          by_cases h : i.val < 137349
          case pos =>
            by_cases h : i.val < 137347
            case pos =>
              have hir : i = (137346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137346
            case neg =>
              by_cases h : i.val < 137348
              case pos =>
                have hir : i = (137347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137347
              case neg =>
                have hir : i = (137348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137348
          case neg =>
            by_cases h : i.val < 137350
            case pos =>
              have hir : i = (137349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137349
            case neg =>
              by_cases h : i.val < 137351
              case pos =>
                have hir : i = (137350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137350
              case neg =>
                have hir : i = (137351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137351
      case neg =>
        by_cases h : i.val < 137358
        case pos =>
          by_cases h : i.val < 137355
          case pos =>
            by_cases h : i.val < 137353
            case pos =>
              have hir : i = (137352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137352
            case neg =>
              by_cases h : i.val < 137354
              case pos =>
                have hir : i = (137353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137353
              case neg =>
                have hir : i = (137354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137354
          case neg =>
            by_cases h : i.val < 137356
            case pos =>
              have hir : i = (137355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137355
            case neg =>
              by_cases h : i.val < 137357
              case pos =>
                have hir : i = (137356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137356
              case neg =>
                have hir : i = (137357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137357
        case neg =>
          by_cases h : i.val < 137361
          case pos =>
            by_cases h : i.val < 137359
            case pos =>
              have hir : i = (137358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137358
            case neg =>
              by_cases h : i.val < 137360
              case pos =>
                have hir : i = (137359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137359
              case neg =>
                have hir : i = (137360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137360
          case neg =>
            by_cases h : i.val < 137363
            case pos =>
              by_cases h : i.val < 137362
              case pos =>
                have hir : i = (137361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137361
              case neg =>
                have hir : i = (137362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137362
            case neg =>
              by_cases h : i.val < 137364
              case pos =>
                have hir : i = (137363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137363
              case neg =>
                have hir : i = (137364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137364
    case neg =>
      by_cases h : i.val < 137377
      case pos =>
        by_cases h : i.val < 137371
        case pos =>
          by_cases h : i.val < 137368
          case pos =>
            by_cases h : i.val < 137366
            case pos =>
              have hir : i = (137365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137365
            case neg =>
              by_cases h : i.val < 137367
              case pos =>
                have hir : i = (137366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137366
              case neg =>
                have hir : i = (137367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137367
          case neg =>
            by_cases h : i.val < 137369
            case pos =>
              have hir : i = (137368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137368
            case neg =>
              by_cases h : i.val < 137370
              case pos =>
                have hir : i = (137369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137369
              case neg =>
                have hir : i = (137370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137370
        case neg =>
          by_cases h : i.val < 137374
          case pos =>
            by_cases h : i.val < 137372
            case pos =>
              have hir : i = (137371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137371
            case neg =>
              by_cases h : i.val < 137373
              case pos =>
                have hir : i = (137372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137372
              case neg =>
                have hir : i = (137373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137373
          case neg =>
            by_cases h : i.val < 137375
            case pos =>
              have hir : i = (137374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137374
            case neg =>
              by_cases h : i.val < 137376
              case pos =>
                have hir : i = (137375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137375
              case neg =>
                have hir : i = (137376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137376
      case neg =>
        by_cases h : i.val < 137383
        case pos =>
          by_cases h : i.val < 137380
          case pos =>
            by_cases h : i.val < 137378
            case pos =>
              have hir : i = (137377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137377
            case neg =>
              by_cases h : i.val < 137379
              case pos =>
                have hir : i = (137378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137378
              case neg =>
                have hir : i = (137379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137379
          case neg =>
            by_cases h : i.val < 137381
            case pos =>
              have hir : i = (137380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137380
            case neg =>
              by_cases h : i.val < 137382
              case pos =>
                have hir : i = (137381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137381
              case neg =>
                have hir : i = (137382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137382
        case neg =>
          by_cases h : i.val < 137386
          case pos =>
            by_cases h : i.val < 137384
            case pos =>
              have hir : i = (137383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137383
            case neg =>
              by_cases h : i.val < 137385
              case pos =>
                have hir : i = (137384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137384
              case neg =>
                have hir : i = (137385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137385
          case neg =>
            by_cases h : i.val < 137388
            case pos =>
              by_cases h : i.val < 137387
              case pos =>
                have hir : i = (137386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137386
              case neg =>
                have hir : i = (137387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137387
            case neg =>
              by_cases h : i.val < 137389
              case pos =>
                have hir : i = (137388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137388
              case neg =>
                have hir : i = (137389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137389
  case neg =>
    by_cases h : i.val < 137415
    case pos =>
      by_cases h : i.val < 137402
      case pos =>
        by_cases h : i.val < 137396
        case pos =>
          by_cases h : i.val < 137393
          case pos =>
            by_cases h : i.val < 137391
            case pos =>
              have hir : i = (137390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137390
            case neg =>
              by_cases h : i.val < 137392
              case pos =>
                have hir : i = (137391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137391
              case neg =>
                have hir : i = (137392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137392
          case neg =>
            by_cases h : i.val < 137394
            case pos =>
              have hir : i = (137393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137393
            case neg =>
              by_cases h : i.val < 137395
              case pos =>
                have hir : i = (137394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137394
              case neg =>
                have hir : i = (137395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137395
        case neg =>
          by_cases h : i.val < 137399
          case pos =>
            by_cases h : i.val < 137397
            case pos =>
              have hir : i = (137396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137396
            case neg =>
              by_cases h : i.val < 137398
              case pos =>
                have hir : i = (137397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137397
              case neg =>
                have hir : i = (137398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137398
          case neg =>
            by_cases h : i.val < 137400
            case pos =>
              have hir : i = (137399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137399
            case neg =>
              by_cases h : i.val < 137401
              case pos =>
                have hir : i = (137400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137400
              case neg =>
                have hir : i = (137401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137401
      case neg =>
        by_cases h : i.val < 137408
        case pos =>
          by_cases h : i.val < 137405
          case pos =>
            by_cases h : i.val < 137403
            case pos =>
              have hir : i = (137402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137402
            case neg =>
              by_cases h : i.val < 137404
              case pos =>
                have hir : i = (137403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137403
              case neg =>
                have hir : i = (137404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137404
          case neg =>
            by_cases h : i.val < 137406
            case pos =>
              have hir : i = (137405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137405
            case neg =>
              by_cases h : i.val < 137407
              case pos =>
                have hir : i = (137406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137406
              case neg =>
                have hir : i = (137407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137407
        case neg =>
          by_cases h : i.val < 137411
          case pos =>
            by_cases h : i.val < 137409
            case pos =>
              have hir : i = (137408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137408
            case neg =>
              by_cases h : i.val < 137410
              case pos =>
                have hir : i = (137409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137409
              case neg =>
                have hir : i = (137410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137410
          case neg =>
            by_cases h : i.val < 137413
            case pos =>
              by_cases h : i.val < 137412
              case pos =>
                have hir : i = (137411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137411
              case neg =>
                have hir : i = (137412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137412
            case neg =>
              by_cases h : i.val < 137414
              case pos =>
                have hir : i = (137413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137413
              case neg =>
                have hir : i = (137414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137414
    case neg =>
      by_cases h : i.val < 137427
      case pos =>
        by_cases h : i.val < 137421
        case pos =>
          by_cases h : i.val < 137418
          case pos =>
            by_cases h : i.val < 137416
            case pos =>
              have hir : i = (137415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137415
            case neg =>
              by_cases h : i.val < 137417
              case pos =>
                have hir : i = (137416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137416
              case neg =>
                have hir : i = (137417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137417
          case neg =>
            by_cases h : i.val < 137419
            case pos =>
              have hir : i = (137418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137418
            case neg =>
              by_cases h : i.val < 137420
              case pos =>
                have hir : i = (137419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137419
              case neg =>
                have hir : i = (137420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137420
        case neg =>
          by_cases h : i.val < 137424
          case pos =>
            by_cases h : i.val < 137422
            case pos =>
              have hir : i = (137421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137421
            case neg =>
              by_cases h : i.val < 137423
              case pos =>
                have hir : i = (137422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137422
              case neg =>
                have hir : i = (137423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137423
          case neg =>
            by_cases h : i.val < 137425
            case pos =>
              have hir : i = (137424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137424
            case neg =>
              by_cases h : i.val < 137426
              case pos =>
                have hir : i = (137425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137425
              case neg =>
                have hir : i = (137426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137426
      case neg =>
        by_cases h : i.val < 137433
        case pos =>
          by_cases h : i.val < 137430
          case pos =>
            by_cases h : i.val < 137428
            case pos =>
              have hir : i = (137427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137427
            case neg =>
              by_cases h : i.val < 137429
              case pos =>
                have hir : i = (137428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137428
              case neg =>
                have hir : i = (137429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137429
          case neg =>
            by_cases h : i.val < 137431
            case pos =>
              have hir : i = (137430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137430
            case neg =>
              by_cases h : i.val < 137432
              case pos =>
                have hir : i = (137431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137431
              case neg =>
                have hir : i = (137432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137432
        case neg =>
          by_cases h : i.val < 137436
          case pos =>
            by_cases h : i.val < 137434
            case pos =>
              have hir : i = (137433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137433
            case neg =>
              by_cases h : i.val < 137435
              case pos =>
                have hir : i = (137434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137434
              case neg =>
                have hir : i = (137435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137435
          case neg =>
            by_cases h : i.val < 137438
            case pos =>
              by_cases h : i.val < 137437
              case pos =>
                have hir : i = (137436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137436
              case neg =>
                have hir : i = (137437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137437
            case neg =>
              by_cases h : i.val < 137439
              case pos =>
                have hir : i = (137438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137438
              case neg =>
                have hir : i = (137439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I037

/-- The complete scalar relation interval [137440,137540). -/
theorem I038 (i : Fin 149155) (hlo : 137440 ≤ i.val) (hhi : i.val < 137540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 137490
  case pos =>
    by_cases h : i.val < 137465
    case pos =>
      by_cases h : i.val < 137452
      case pos =>
        by_cases h : i.val < 137446
        case pos =>
          by_cases h : i.val < 137443
          case pos =>
            by_cases h : i.val < 137441
            case pos =>
              have hir : i = (137440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137440
            case neg =>
              by_cases h : i.val < 137442
              case pos =>
                have hir : i = (137441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137441
              case neg =>
                have hir : i = (137442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137442
          case neg =>
            by_cases h : i.val < 137444
            case pos =>
              have hir : i = (137443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137443
            case neg =>
              by_cases h : i.val < 137445
              case pos =>
                have hir : i = (137444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137444
              case neg =>
                have hir : i = (137445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137445
        case neg =>
          by_cases h : i.val < 137449
          case pos =>
            by_cases h : i.val < 137447
            case pos =>
              have hir : i = (137446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137446
            case neg =>
              by_cases h : i.val < 137448
              case pos =>
                have hir : i = (137447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137447
              case neg =>
                have hir : i = (137448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137448
          case neg =>
            by_cases h : i.val < 137450
            case pos =>
              have hir : i = (137449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137449
            case neg =>
              by_cases h : i.val < 137451
              case pos =>
                have hir : i = (137450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137450
              case neg =>
                have hir : i = (137451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137451
      case neg =>
        by_cases h : i.val < 137458
        case pos =>
          by_cases h : i.val < 137455
          case pos =>
            by_cases h : i.val < 137453
            case pos =>
              have hir : i = (137452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137452
            case neg =>
              by_cases h : i.val < 137454
              case pos =>
                have hir : i = (137453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137453
              case neg =>
                have hir : i = (137454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137454
          case neg =>
            by_cases h : i.val < 137456
            case pos =>
              have hir : i = (137455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137455
            case neg =>
              by_cases h : i.val < 137457
              case pos =>
                have hir : i = (137456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137456
              case neg =>
                have hir : i = (137457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137457
        case neg =>
          by_cases h : i.val < 137461
          case pos =>
            by_cases h : i.val < 137459
            case pos =>
              have hir : i = (137458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137458
            case neg =>
              by_cases h : i.val < 137460
              case pos =>
                have hir : i = (137459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137459
              case neg =>
                have hir : i = (137460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137460
          case neg =>
            by_cases h : i.val < 137463
            case pos =>
              by_cases h : i.val < 137462
              case pos =>
                have hir : i = (137461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137461
              case neg =>
                have hir : i = (137462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137462
            case neg =>
              by_cases h : i.val < 137464
              case pos =>
                have hir : i = (137463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137463
              case neg =>
                have hir : i = (137464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137464
    case neg =>
      by_cases h : i.val < 137477
      case pos =>
        by_cases h : i.val < 137471
        case pos =>
          by_cases h : i.val < 137468
          case pos =>
            by_cases h : i.val < 137466
            case pos =>
              have hir : i = (137465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137465
            case neg =>
              by_cases h : i.val < 137467
              case pos =>
                have hir : i = (137466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137466
              case neg =>
                have hir : i = (137467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137467
          case neg =>
            by_cases h : i.val < 137469
            case pos =>
              have hir : i = (137468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137468
            case neg =>
              by_cases h : i.val < 137470
              case pos =>
                have hir : i = (137469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137469
              case neg =>
                have hir : i = (137470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137470
        case neg =>
          by_cases h : i.val < 137474
          case pos =>
            by_cases h : i.val < 137472
            case pos =>
              have hir : i = (137471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137471
            case neg =>
              by_cases h : i.val < 137473
              case pos =>
                have hir : i = (137472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137472
              case neg =>
                have hir : i = (137473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137473
          case neg =>
            by_cases h : i.val < 137475
            case pos =>
              have hir : i = (137474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137474
            case neg =>
              by_cases h : i.val < 137476
              case pos =>
                have hir : i = (137475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137475
              case neg =>
                have hir : i = (137476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137476
      case neg =>
        by_cases h : i.val < 137483
        case pos =>
          by_cases h : i.val < 137480
          case pos =>
            by_cases h : i.val < 137478
            case pos =>
              have hir : i = (137477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137477
            case neg =>
              by_cases h : i.val < 137479
              case pos =>
                have hir : i = (137478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137478
              case neg =>
                have hir : i = (137479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137479
          case neg =>
            by_cases h : i.val < 137481
            case pos =>
              have hir : i = (137480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137480
            case neg =>
              by_cases h : i.val < 137482
              case pos =>
                have hir : i = (137481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137481
              case neg =>
                have hir : i = (137482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137482
        case neg =>
          by_cases h : i.val < 137486
          case pos =>
            by_cases h : i.val < 137484
            case pos =>
              have hir : i = (137483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137483
            case neg =>
              by_cases h : i.val < 137485
              case pos =>
                have hir : i = (137484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137484
              case neg =>
                have hir : i = (137485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137485
          case neg =>
            by_cases h : i.val < 137488
            case pos =>
              by_cases h : i.val < 137487
              case pos =>
                have hir : i = (137486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137486
              case neg =>
                have hir : i = (137487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137487
            case neg =>
              by_cases h : i.val < 137489
              case pos =>
                have hir : i = (137488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137488
              case neg =>
                have hir : i = (137489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137489
  case neg =>
    by_cases h : i.val < 137515
    case pos =>
      by_cases h : i.val < 137502
      case pos =>
        by_cases h : i.val < 137496
        case pos =>
          by_cases h : i.val < 137493
          case pos =>
            by_cases h : i.val < 137491
            case pos =>
              have hir : i = (137490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137490
            case neg =>
              by_cases h : i.val < 137492
              case pos =>
                have hir : i = (137491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137491
              case neg =>
                have hir : i = (137492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137492
          case neg =>
            by_cases h : i.val < 137494
            case pos =>
              have hir : i = (137493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137493
            case neg =>
              by_cases h : i.val < 137495
              case pos =>
                have hir : i = (137494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137494
              case neg =>
                have hir : i = (137495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137495
        case neg =>
          by_cases h : i.val < 137499
          case pos =>
            by_cases h : i.val < 137497
            case pos =>
              have hir : i = (137496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137496
            case neg =>
              by_cases h : i.val < 137498
              case pos =>
                have hir : i = (137497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137497
              case neg =>
                have hir : i = (137498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137498
          case neg =>
            by_cases h : i.val < 137500
            case pos =>
              have hir : i = (137499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137499
            case neg =>
              by_cases h : i.val < 137501
              case pos =>
                have hir : i = (137500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137500
              case neg =>
                have hir : i = (137501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137501
      case neg =>
        by_cases h : i.val < 137508
        case pos =>
          by_cases h : i.val < 137505
          case pos =>
            by_cases h : i.val < 137503
            case pos =>
              have hir : i = (137502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137502
            case neg =>
              by_cases h : i.val < 137504
              case pos =>
                have hir : i = (137503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137503
              case neg =>
                have hir : i = (137504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137504
          case neg =>
            by_cases h : i.val < 137506
            case pos =>
              have hir : i = (137505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137505
            case neg =>
              by_cases h : i.val < 137507
              case pos =>
                have hir : i = (137506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137506
              case neg =>
                have hir : i = (137507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137507
        case neg =>
          by_cases h : i.val < 137511
          case pos =>
            by_cases h : i.val < 137509
            case pos =>
              have hir : i = (137508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137508
            case neg =>
              by_cases h : i.val < 137510
              case pos =>
                have hir : i = (137509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137509
              case neg =>
                have hir : i = (137510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137510
          case neg =>
            by_cases h : i.val < 137513
            case pos =>
              by_cases h : i.val < 137512
              case pos =>
                have hir : i = (137511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137511
              case neg =>
                have hir : i = (137512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137512
            case neg =>
              by_cases h : i.val < 137514
              case pos =>
                have hir : i = (137513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137513
              case neg =>
                have hir : i = (137514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137514
    case neg =>
      by_cases h : i.val < 137527
      case pos =>
        by_cases h : i.val < 137521
        case pos =>
          by_cases h : i.val < 137518
          case pos =>
            by_cases h : i.val < 137516
            case pos =>
              have hir : i = (137515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137515
            case neg =>
              by_cases h : i.val < 137517
              case pos =>
                have hir : i = (137516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137516
              case neg =>
                have hir : i = (137517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137517
          case neg =>
            by_cases h : i.val < 137519
            case pos =>
              have hir : i = (137518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137518
            case neg =>
              by_cases h : i.val < 137520
              case pos =>
                have hir : i = (137519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137519
              case neg =>
                have hir : i = (137520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137520
        case neg =>
          by_cases h : i.val < 137524
          case pos =>
            by_cases h : i.val < 137522
            case pos =>
              have hir : i = (137521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137521
            case neg =>
              by_cases h : i.val < 137523
              case pos =>
                have hir : i = (137522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137522
              case neg =>
                have hir : i = (137523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137523
          case neg =>
            by_cases h : i.val < 137525
            case pos =>
              have hir : i = (137524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137524
            case neg =>
              by_cases h : i.val < 137526
              case pos =>
                have hir : i = (137525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137525
              case neg =>
                have hir : i = (137526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137526
      case neg =>
        by_cases h : i.val < 137533
        case pos =>
          by_cases h : i.val < 137530
          case pos =>
            by_cases h : i.val < 137528
            case pos =>
              have hir : i = (137527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137527
            case neg =>
              by_cases h : i.val < 137529
              case pos =>
                have hir : i = (137528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137528
              case neg =>
                have hir : i = (137529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137529
          case neg =>
            by_cases h : i.val < 137531
            case pos =>
              have hir : i = (137530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137530
            case neg =>
              by_cases h : i.val < 137532
              case pos =>
                have hir : i = (137531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137531
              case neg =>
                have hir : i = (137532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137532
        case neg =>
          by_cases h : i.val < 137536
          case pos =>
            by_cases h : i.val < 137534
            case pos =>
              have hir : i = (137533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137533
            case neg =>
              by_cases h : i.val < 137535
              case pos =>
                have hir : i = (137534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137534
              case neg =>
                have hir : i = (137535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137535
          case neg =>
            by_cases h : i.val < 137538
            case pos =>
              by_cases h : i.val < 137537
              case pos =>
                have hir : i = (137536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137536
              case neg =>
                have hir : i = (137537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137537
            case neg =>
              by_cases h : i.val < 137539
              case pos =>
                have hir : i = (137538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137538
              case neg =>
                have hir : i = (137539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I038

/-- The complete scalar relation interval [137540,137640). -/
theorem I039 (i : Fin 149155) (hlo : 137540 ≤ i.val) (hhi : i.val < 137640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 137590
  case pos =>
    by_cases h : i.val < 137565
    case pos =>
      by_cases h : i.val < 137552
      case pos =>
        by_cases h : i.val < 137546
        case pos =>
          by_cases h : i.val < 137543
          case pos =>
            by_cases h : i.val < 137541
            case pos =>
              have hir : i = (137540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137540
            case neg =>
              by_cases h : i.val < 137542
              case pos =>
                have hir : i = (137541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137541
              case neg =>
                have hir : i = (137542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137542
          case neg =>
            by_cases h : i.val < 137544
            case pos =>
              have hir : i = (137543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137543
            case neg =>
              by_cases h : i.val < 137545
              case pos =>
                have hir : i = (137544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137544
              case neg =>
                have hir : i = (137545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137545
        case neg =>
          by_cases h : i.val < 137549
          case pos =>
            by_cases h : i.val < 137547
            case pos =>
              have hir : i = (137546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137546
            case neg =>
              by_cases h : i.val < 137548
              case pos =>
                have hir : i = (137547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137547
              case neg =>
                have hir : i = (137548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137548
          case neg =>
            by_cases h : i.val < 137550
            case pos =>
              have hir : i = (137549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137549
            case neg =>
              by_cases h : i.val < 137551
              case pos =>
                have hir : i = (137550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137550
              case neg =>
                have hir : i = (137551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137551
      case neg =>
        by_cases h : i.val < 137558
        case pos =>
          by_cases h : i.val < 137555
          case pos =>
            by_cases h : i.val < 137553
            case pos =>
              have hir : i = (137552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137552
            case neg =>
              by_cases h : i.val < 137554
              case pos =>
                have hir : i = (137553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137553
              case neg =>
                have hir : i = (137554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137554
          case neg =>
            by_cases h : i.val < 137556
            case pos =>
              have hir : i = (137555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137555
            case neg =>
              by_cases h : i.val < 137557
              case pos =>
                have hir : i = (137556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137556
              case neg =>
                have hir : i = (137557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137557
        case neg =>
          by_cases h : i.val < 137561
          case pos =>
            by_cases h : i.val < 137559
            case pos =>
              have hir : i = (137558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137558
            case neg =>
              by_cases h : i.val < 137560
              case pos =>
                have hir : i = (137559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137559
              case neg =>
                have hir : i = (137560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137560
          case neg =>
            by_cases h : i.val < 137563
            case pos =>
              by_cases h : i.val < 137562
              case pos =>
                have hir : i = (137561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137561
              case neg =>
                have hir : i = (137562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137562
            case neg =>
              by_cases h : i.val < 137564
              case pos =>
                have hir : i = (137563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137563
              case neg =>
                have hir : i = (137564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137564
    case neg =>
      by_cases h : i.val < 137577
      case pos =>
        by_cases h : i.val < 137571
        case pos =>
          by_cases h : i.val < 137568
          case pos =>
            by_cases h : i.val < 137566
            case pos =>
              have hir : i = (137565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137565
            case neg =>
              by_cases h : i.val < 137567
              case pos =>
                have hir : i = (137566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137566
              case neg =>
                have hir : i = (137567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137567
          case neg =>
            by_cases h : i.val < 137569
            case pos =>
              have hir : i = (137568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137568
            case neg =>
              by_cases h : i.val < 137570
              case pos =>
                have hir : i = (137569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137569
              case neg =>
                have hir : i = (137570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137570
        case neg =>
          by_cases h : i.val < 137574
          case pos =>
            by_cases h : i.val < 137572
            case pos =>
              have hir : i = (137571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137571
            case neg =>
              by_cases h : i.val < 137573
              case pos =>
                have hir : i = (137572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137572
              case neg =>
                have hir : i = (137573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137573
          case neg =>
            by_cases h : i.val < 137575
            case pos =>
              have hir : i = (137574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137574
            case neg =>
              by_cases h : i.val < 137576
              case pos =>
                have hir : i = (137575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137575
              case neg =>
                have hir : i = (137576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137576
      case neg =>
        by_cases h : i.val < 137583
        case pos =>
          by_cases h : i.val < 137580
          case pos =>
            by_cases h : i.val < 137578
            case pos =>
              have hir : i = (137577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137577
            case neg =>
              by_cases h : i.val < 137579
              case pos =>
                have hir : i = (137578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137578
              case neg =>
                have hir : i = (137579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137579
          case neg =>
            by_cases h : i.val < 137581
            case pos =>
              have hir : i = (137580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137580
            case neg =>
              by_cases h : i.val < 137582
              case pos =>
                have hir : i = (137581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137581
              case neg =>
                have hir : i = (137582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137582
        case neg =>
          by_cases h : i.val < 137586
          case pos =>
            by_cases h : i.val < 137584
            case pos =>
              have hir : i = (137583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137583
            case neg =>
              by_cases h : i.val < 137585
              case pos =>
                have hir : i = (137584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137584
              case neg =>
                have hir : i = (137585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137585
          case neg =>
            by_cases h : i.val < 137588
            case pos =>
              by_cases h : i.val < 137587
              case pos =>
                have hir : i = (137586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137586
              case neg =>
                have hir : i = (137587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137587
            case neg =>
              by_cases h : i.val < 137589
              case pos =>
                have hir : i = (137588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137588
              case neg =>
                have hir : i = (137589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137589
  case neg =>
    by_cases h : i.val < 137615
    case pos =>
      by_cases h : i.val < 137602
      case pos =>
        by_cases h : i.val < 137596
        case pos =>
          by_cases h : i.val < 137593
          case pos =>
            by_cases h : i.val < 137591
            case pos =>
              have hir : i = (137590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137590
            case neg =>
              by_cases h : i.val < 137592
              case pos =>
                have hir : i = (137591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137591
              case neg =>
                have hir : i = (137592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137592
          case neg =>
            by_cases h : i.val < 137594
            case pos =>
              have hir : i = (137593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137593
            case neg =>
              by_cases h : i.val < 137595
              case pos =>
                have hir : i = (137594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137594
              case neg =>
                have hir : i = (137595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137595
        case neg =>
          by_cases h : i.val < 137599
          case pos =>
            by_cases h : i.val < 137597
            case pos =>
              have hir : i = (137596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137596
            case neg =>
              by_cases h : i.val < 137598
              case pos =>
                have hir : i = (137597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137597
              case neg =>
                have hir : i = (137598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137598
          case neg =>
            by_cases h : i.val < 137600
            case pos =>
              have hir : i = (137599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137599
            case neg =>
              by_cases h : i.val < 137601
              case pos =>
                have hir : i = (137600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137600
              case neg =>
                have hir : i = (137601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137601
      case neg =>
        by_cases h : i.val < 137608
        case pos =>
          by_cases h : i.val < 137605
          case pos =>
            by_cases h : i.val < 137603
            case pos =>
              have hir : i = (137602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137602
            case neg =>
              by_cases h : i.val < 137604
              case pos =>
                have hir : i = (137603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137603
              case neg =>
                have hir : i = (137604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137604
          case neg =>
            by_cases h : i.val < 137606
            case pos =>
              have hir : i = (137605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137605
            case neg =>
              by_cases h : i.val < 137607
              case pos =>
                have hir : i = (137606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137606
              case neg =>
                have hir : i = (137607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137607
        case neg =>
          by_cases h : i.val < 137611
          case pos =>
            by_cases h : i.val < 137609
            case pos =>
              have hir : i = (137608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137608
            case neg =>
              by_cases h : i.val < 137610
              case pos =>
                have hir : i = (137609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137609
              case neg =>
                have hir : i = (137610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137610
          case neg =>
            by_cases h : i.val < 137613
            case pos =>
              by_cases h : i.val < 137612
              case pos =>
                have hir : i = (137611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137611
              case neg =>
                have hir : i = (137612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137612
            case neg =>
              by_cases h : i.val < 137614
              case pos =>
                have hir : i = (137613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137613
              case neg =>
                have hir : i = (137614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137614
    case neg =>
      by_cases h : i.val < 137627
      case pos =>
        by_cases h : i.val < 137621
        case pos =>
          by_cases h : i.val < 137618
          case pos =>
            by_cases h : i.val < 137616
            case pos =>
              have hir : i = (137615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137615
            case neg =>
              by_cases h : i.val < 137617
              case pos =>
                have hir : i = (137616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137616
              case neg =>
                have hir : i = (137617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137617
          case neg =>
            by_cases h : i.val < 137619
            case pos =>
              have hir : i = (137618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137618
            case neg =>
              by_cases h : i.val < 137620
              case pos =>
                have hir : i = (137619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137619
              case neg =>
                have hir : i = (137620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137620
        case neg =>
          by_cases h : i.val < 137624
          case pos =>
            by_cases h : i.val < 137622
            case pos =>
              have hir : i = (137621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137621
            case neg =>
              by_cases h : i.val < 137623
              case pos =>
                have hir : i = (137622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137622
              case neg =>
                have hir : i = (137623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137623
          case neg =>
            by_cases h : i.val < 137625
            case pos =>
              have hir : i = (137624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137624
            case neg =>
              by_cases h : i.val < 137626
              case pos =>
                have hir : i = (137625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137625
              case neg =>
                have hir : i = (137626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137626
      case neg =>
        by_cases h : i.val < 137633
        case pos =>
          by_cases h : i.val < 137630
          case pos =>
            by_cases h : i.val < 137628
            case pos =>
              have hir : i = (137627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137627
            case neg =>
              by_cases h : i.val < 137629
              case pos =>
                have hir : i = (137628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137628
              case neg =>
                have hir : i = (137629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137629
          case neg =>
            by_cases h : i.val < 137631
            case pos =>
              have hir : i = (137630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137630
            case neg =>
              by_cases h : i.val < 137632
              case pos =>
                have hir : i = (137631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137631
              case neg =>
                have hir : i = (137632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137632
        case neg =>
          by_cases h : i.val < 137636
          case pos =>
            by_cases h : i.val < 137634
            case pos =>
              have hir : i = (137633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137633
            case neg =>
              by_cases h : i.val < 137635
              case pos =>
                have hir : i = (137634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137634
              case neg =>
                have hir : i = (137635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137635
          case neg =>
            by_cases h : i.val < 137638
            case pos =>
              by_cases h : i.val < 137637
              case pos =>
                have hir : i = (137636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137636
              case neg =>
                have hir : i = (137637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137637
            case neg =>
              by_cases h : i.val < 137639
              case pos =>
                have hir : i = (137638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137638
              case neg =>
                have hir : i = (137639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I039

end Elkies28.K28ScalarFactorization.Intervals
