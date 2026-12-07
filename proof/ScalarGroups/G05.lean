import ScalarRows.H049
import ScalarRows.H050
import ScalarRows.H051
import ScalarRows.H052
import ScalarRows.H053
import ScalarRows.H054
import ScalarRows.H055
import ScalarRows.H056
import ScalarRows.H057
import ScalarRows.H058
import ScalarRows.H059

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [138640,138740). -/
theorem I050 (i : Fin 149155) (hlo : 138640 ≤ i.val) (hhi : i.val < 138740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 138690
  case pos =>
    by_cases h : i.val < 138665
    case pos =>
      by_cases h : i.val < 138652
      case pos =>
        by_cases h : i.val < 138646
        case pos =>
          by_cases h : i.val < 138643
          case pos =>
            by_cases h : i.val < 138641
            case pos =>
              have hir : i = (138640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138640
            case neg =>
              by_cases h : i.val < 138642
              case pos =>
                have hir : i = (138641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138641
              case neg =>
                have hir : i = (138642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138642
          case neg =>
            by_cases h : i.val < 138644
            case pos =>
              have hir : i = (138643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138643
            case neg =>
              by_cases h : i.val < 138645
              case pos =>
                have hir : i = (138644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138644
              case neg =>
                have hir : i = (138645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138645
        case neg =>
          by_cases h : i.val < 138649
          case pos =>
            by_cases h : i.val < 138647
            case pos =>
              have hir : i = (138646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138646
            case neg =>
              by_cases h : i.val < 138648
              case pos =>
                have hir : i = (138647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138647
              case neg =>
                have hir : i = (138648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138648
          case neg =>
            by_cases h : i.val < 138650
            case pos =>
              have hir : i = (138649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138649
            case neg =>
              by_cases h : i.val < 138651
              case pos =>
                have hir : i = (138650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138650
              case neg =>
                have hir : i = (138651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138651
      case neg =>
        by_cases h : i.val < 138658
        case pos =>
          by_cases h : i.val < 138655
          case pos =>
            by_cases h : i.val < 138653
            case pos =>
              have hir : i = (138652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138652
            case neg =>
              by_cases h : i.val < 138654
              case pos =>
                have hir : i = (138653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138653
              case neg =>
                have hir : i = (138654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138654
          case neg =>
            by_cases h : i.val < 138656
            case pos =>
              have hir : i = (138655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138655
            case neg =>
              by_cases h : i.val < 138657
              case pos =>
                have hir : i = (138656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138656
              case neg =>
                have hir : i = (138657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138657
        case neg =>
          by_cases h : i.val < 138661
          case pos =>
            by_cases h : i.val < 138659
            case pos =>
              have hir : i = (138658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138658
            case neg =>
              by_cases h : i.val < 138660
              case pos =>
                have hir : i = (138659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138659
              case neg =>
                have hir : i = (138660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138660
          case neg =>
            by_cases h : i.val < 138663
            case pos =>
              by_cases h : i.val < 138662
              case pos =>
                have hir : i = (138661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138661
              case neg =>
                have hir : i = (138662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138662
            case neg =>
              by_cases h : i.val < 138664
              case pos =>
                have hir : i = (138663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138663
              case neg =>
                have hir : i = (138664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138664
    case neg =>
      by_cases h : i.val < 138677
      case pos =>
        by_cases h : i.val < 138671
        case pos =>
          by_cases h : i.val < 138668
          case pos =>
            by_cases h : i.val < 138666
            case pos =>
              have hir : i = (138665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138665
            case neg =>
              by_cases h : i.val < 138667
              case pos =>
                have hir : i = (138666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138666
              case neg =>
                have hir : i = (138667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138667
          case neg =>
            by_cases h : i.val < 138669
            case pos =>
              have hir : i = (138668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138668
            case neg =>
              by_cases h : i.val < 138670
              case pos =>
                have hir : i = (138669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138669
              case neg =>
                have hir : i = (138670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138670
        case neg =>
          by_cases h : i.val < 138674
          case pos =>
            by_cases h : i.val < 138672
            case pos =>
              have hir : i = (138671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138671
            case neg =>
              by_cases h : i.val < 138673
              case pos =>
                have hir : i = (138672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138672
              case neg =>
                have hir : i = (138673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138673
          case neg =>
            by_cases h : i.val < 138675
            case pos =>
              have hir : i = (138674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138674
            case neg =>
              by_cases h : i.val < 138676
              case pos =>
                have hir : i = (138675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138675
              case neg =>
                have hir : i = (138676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138676
      case neg =>
        by_cases h : i.val < 138683
        case pos =>
          by_cases h : i.val < 138680
          case pos =>
            by_cases h : i.val < 138678
            case pos =>
              have hir : i = (138677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138677
            case neg =>
              by_cases h : i.val < 138679
              case pos =>
                have hir : i = (138678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138678
              case neg =>
                have hir : i = (138679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138679
          case neg =>
            by_cases h : i.val < 138681
            case pos =>
              have hir : i = (138680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138680
            case neg =>
              by_cases h : i.val < 138682
              case pos =>
                have hir : i = (138681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138681
              case neg =>
                have hir : i = (138682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138682
        case neg =>
          by_cases h : i.val < 138686
          case pos =>
            by_cases h : i.val < 138684
            case pos =>
              have hir : i = (138683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138683
            case neg =>
              by_cases h : i.val < 138685
              case pos =>
                have hir : i = (138684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138684
              case neg =>
                have hir : i = (138685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138685
          case neg =>
            by_cases h : i.val < 138688
            case pos =>
              by_cases h : i.val < 138687
              case pos =>
                have hir : i = (138686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138686
              case neg =>
                have hir : i = (138687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138687
            case neg =>
              by_cases h : i.val < 138689
              case pos =>
                have hir : i = (138688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138688
              case neg =>
                have hir : i = (138689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138689
  case neg =>
    by_cases h : i.val < 138715
    case pos =>
      by_cases h : i.val < 138702
      case pos =>
        by_cases h : i.val < 138696
        case pos =>
          by_cases h : i.val < 138693
          case pos =>
            by_cases h : i.val < 138691
            case pos =>
              have hir : i = (138690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138690
            case neg =>
              by_cases h : i.val < 138692
              case pos =>
                have hir : i = (138691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138691
              case neg =>
                have hir : i = (138692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138692
          case neg =>
            by_cases h : i.val < 138694
            case pos =>
              have hir : i = (138693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138693
            case neg =>
              by_cases h : i.val < 138695
              case pos =>
                have hir : i = (138694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138694
              case neg =>
                have hir : i = (138695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138695
        case neg =>
          by_cases h : i.val < 138699
          case pos =>
            by_cases h : i.val < 138697
            case pos =>
              have hir : i = (138696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138696
            case neg =>
              by_cases h : i.val < 138698
              case pos =>
                have hir : i = (138697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138697
              case neg =>
                have hir : i = (138698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138698
          case neg =>
            by_cases h : i.val < 138700
            case pos =>
              have hir : i = (138699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138699
            case neg =>
              by_cases h : i.val < 138701
              case pos =>
                have hir : i = (138700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138700
              case neg =>
                have hir : i = (138701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138701
      case neg =>
        by_cases h : i.val < 138708
        case pos =>
          by_cases h : i.val < 138705
          case pos =>
            by_cases h : i.val < 138703
            case pos =>
              have hir : i = (138702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138702
            case neg =>
              by_cases h : i.val < 138704
              case pos =>
                have hir : i = (138703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138703
              case neg =>
                have hir : i = (138704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138704
          case neg =>
            by_cases h : i.val < 138706
            case pos =>
              have hir : i = (138705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138705
            case neg =>
              by_cases h : i.val < 138707
              case pos =>
                have hir : i = (138706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138706
              case neg =>
                have hir : i = (138707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138707
        case neg =>
          by_cases h : i.val < 138711
          case pos =>
            by_cases h : i.val < 138709
            case pos =>
              have hir : i = (138708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138708
            case neg =>
              by_cases h : i.val < 138710
              case pos =>
                have hir : i = (138709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138709
              case neg =>
                have hir : i = (138710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138710
          case neg =>
            by_cases h : i.val < 138713
            case pos =>
              by_cases h : i.val < 138712
              case pos =>
                have hir : i = (138711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138711
              case neg =>
                have hir : i = (138712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138712
            case neg =>
              by_cases h : i.val < 138714
              case pos =>
                have hir : i = (138713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138713
              case neg =>
                have hir : i = (138714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138714
    case neg =>
      by_cases h : i.val < 138727
      case pos =>
        by_cases h : i.val < 138721
        case pos =>
          by_cases h : i.val < 138718
          case pos =>
            by_cases h : i.val < 138716
            case pos =>
              have hir : i = (138715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138715
            case neg =>
              by_cases h : i.val < 138717
              case pos =>
                have hir : i = (138716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138716
              case neg =>
                have hir : i = (138717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138717
          case neg =>
            by_cases h : i.val < 138719
            case pos =>
              have hir : i = (138718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138718
            case neg =>
              by_cases h : i.val < 138720
              case pos =>
                have hir : i = (138719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138719
              case neg =>
                have hir : i = (138720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138720
        case neg =>
          by_cases h : i.val < 138724
          case pos =>
            by_cases h : i.val < 138722
            case pos =>
              have hir : i = (138721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138721
            case neg =>
              by_cases h : i.val < 138723
              case pos =>
                have hir : i = (138722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138722
              case neg =>
                have hir : i = (138723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138723
          case neg =>
            by_cases h : i.val < 138725
            case pos =>
              have hir : i = (138724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138724
            case neg =>
              by_cases h : i.val < 138726
              case pos =>
                have hir : i = (138725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138725
              case neg =>
                have hir : i = (138726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138726
      case neg =>
        by_cases h : i.val < 138733
        case pos =>
          by_cases h : i.val < 138730
          case pos =>
            by_cases h : i.val < 138728
            case pos =>
              have hir : i = (138727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138727
            case neg =>
              by_cases h : i.val < 138729
              case pos =>
                have hir : i = (138728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138728
              case neg =>
                have hir : i = (138729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138729
          case neg =>
            by_cases h : i.val < 138731
            case pos =>
              have hir : i = (138730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138730
            case neg =>
              by_cases h : i.val < 138732
              case pos =>
                have hir : i = (138731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138731
              case neg =>
                have hir : i = (138732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138732
        case neg =>
          by_cases h : i.val < 138736
          case pos =>
            by_cases h : i.val < 138734
            case pos =>
              have hir : i = (138733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138733
            case neg =>
              by_cases h : i.val < 138735
              case pos =>
                have hir : i = (138734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138734
              case neg =>
                have hir : i = (138735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138735
          case neg =>
            by_cases h : i.val < 138738
            case pos =>
              by_cases h : i.val < 138737
              case pos =>
                have hir : i = (138736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138736
              case neg =>
                have hir : i = (138737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138737
            case neg =>
              by_cases h : i.val < 138739
              case pos =>
                have hir : i = (138738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138738
              case neg =>
                have hir : i = (138739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I050

/-- The complete scalar relation interval [138740,138840). -/
theorem I051 (i : Fin 149155) (hlo : 138740 ≤ i.val) (hhi : i.val < 138840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 138790
  case pos =>
    by_cases h : i.val < 138765
    case pos =>
      by_cases h : i.val < 138752
      case pos =>
        by_cases h : i.val < 138746
        case pos =>
          by_cases h : i.val < 138743
          case pos =>
            by_cases h : i.val < 138741
            case pos =>
              have hir : i = (138740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138740
            case neg =>
              by_cases h : i.val < 138742
              case pos =>
                have hir : i = (138741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138741
              case neg =>
                have hir : i = (138742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138742
          case neg =>
            by_cases h : i.val < 138744
            case pos =>
              have hir : i = (138743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138743
            case neg =>
              by_cases h : i.val < 138745
              case pos =>
                have hir : i = (138744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138744
              case neg =>
                have hir : i = (138745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138745
        case neg =>
          by_cases h : i.val < 138749
          case pos =>
            by_cases h : i.val < 138747
            case pos =>
              have hir : i = (138746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138746
            case neg =>
              by_cases h : i.val < 138748
              case pos =>
                have hir : i = (138747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138747
              case neg =>
                have hir : i = (138748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138748
          case neg =>
            by_cases h : i.val < 138750
            case pos =>
              have hir : i = (138749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138749
            case neg =>
              by_cases h : i.val < 138751
              case pos =>
                have hir : i = (138750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138750
              case neg =>
                have hir : i = (138751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138751
      case neg =>
        by_cases h : i.val < 138758
        case pos =>
          by_cases h : i.val < 138755
          case pos =>
            by_cases h : i.val < 138753
            case pos =>
              have hir : i = (138752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138752
            case neg =>
              by_cases h : i.val < 138754
              case pos =>
                have hir : i = (138753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138753
              case neg =>
                have hir : i = (138754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138754
          case neg =>
            by_cases h : i.val < 138756
            case pos =>
              have hir : i = (138755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138755
            case neg =>
              by_cases h : i.val < 138757
              case pos =>
                have hir : i = (138756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138756
              case neg =>
                have hir : i = (138757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138757
        case neg =>
          by_cases h : i.val < 138761
          case pos =>
            by_cases h : i.val < 138759
            case pos =>
              have hir : i = (138758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138758
            case neg =>
              by_cases h : i.val < 138760
              case pos =>
                have hir : i = (138759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138759
              case neg =>
                have hir : i = (138760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138760
          case neg =>
            by_cases h : i.val < 138763
            case pos =>
              by_cases h : i.val < 138762
              case pos =>
                have hir : i = (138761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138761
              case neg =>
                have hir : i = (138762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138762
            case neg =>
              by_cases h : i.val < 138764
              case pos =>
                have hir : i = (138763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138763
              case neg =>
                have hir : i = (138764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138764
    case neg =>
      by_cases h : i.val < 138777
      case pos =>
        by_cases h : i.val < 138771
        case pos =>
          by_cases h : i.val < 138768
          case pos =>
            by_cases h : i.val < 138766
            case pos =>
              have hir : i = (138765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138765
            case neg =>
              by_cases h : i.val < 138767
              case pos =>
                have hir : i = (138766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138766
              case neg =>
                have hir : i = (138767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138767
          case neg =>
            by_cases h : i.val < 138769
            case pos =>
              have hir : i = (138768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138768
            case neg =>
              by_cases h : i.val < 138770
              case pos =>
                have hir : i = (138769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138769
              case neg =>
                have hir : i = (138770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138770
        case neg =>
          by_cases h : i.val < 138774
          case pos =>
            by_cases h : i.val < 138772
            case pos =>
              have hir : i = (138771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138771
            case neg =>
              by_cases h : i.val < 138773
              case pos =>
                have hir : i = (138772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138772
              case neg =>
                have hir : i = (138773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138773
          case neg =>
            by_cases h : i.val < 138775
            case pos =>
              have hir : i = (138774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138774
            case neg =>
              by_cases h : i.val < 138776
              case pos =>
                have hir : i = (138775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138775
              case neg =>
                have hir : i = (138776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138776
      case neg =>
        by_cases h : i.val < 138783
        case pos =>
          by_cases h : i.val < 138780
          case pos =>
            by_cases h : i.val < 138778
            case pos =>
              have hir : i = (138777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138777
            case neg =>
              by_cases h : i.val < 138779
              case pos =>
                have hir : i = (138778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138778
              case neg =>
                have hir : i = (138779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138779
          case neg =>
            by_cases h : i.val < 138781
            case pos =>
              have hir : i = (138780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138780
            case neg =>
              by_cases h : i.val < 138782
              case pos =>
                have hir : i = (138781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138781
              case neg =>
                have hir : i = (138782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138782
        case neg =>
          by_cases h : i.val < 138786
          case pos =>
            by_cases h : i.val < 138784
            case pos =>
              have hir : i = (138783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138783
            case neg =>
              by_cases h : i.val < 138785
              case pos =>
                have hir : i = (138784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138784
              case neg =>
                have hir : i = (138785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138785
          case neg =>
            by_cases h : i.val < 138788
            case pos =>
              by_cases h : i.val < 138787
              case pos =>
                have hir : i = (138786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138786
              case neg =>
                have hir : i = (138787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138787
            case neg =>
              by_cases h : i.val < 138789
              case pos =>
                have hir : i = (138788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138788
              case neg =>
                have hir : i = (138789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138789
  case neg =>
    by_cases h : i.val < 138815
    case pos =>
      by_cases h : i.val < 138802
      case pos =>
        by_cases h : i.val < 138796
        case pos =>
          by_cases h : i.val < 138793
          case pos =>
            by_cases h : i.val < 138791
            case pos =>
              have hir : i = (138790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138790
            case neg =>
              by_cases h : i.val < 138792
              case pos =>
                have hir : i = (138791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138791
              case neg =>
                have hir : i = (138792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138792
          case neg =>
            by_cases h : i.val < 138794
            case pos =>
              have hir : i = (138793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138793
            case neg =>
              by_cases h : i.val < 138795
              case pos =>
                have hir : i = (138794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138794
              case neg =>
                have hir : i = (138795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138795
        case neg =>
          by_cases h : i.val < 138799
          case pos =>
            by_cases h : i.val < 138797
            case pos =>
              have hir : i = (138796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138796
            case neg =>
              by_cases h : i.val < 138798
              case pos =>
                have hir : i = (138797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138797
              case neg =>
                have hir : i = (138798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138798
          case neg =>
            by_cases h : i.val < 138800
            case pos =>
              have hir : i = (138799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138799
            case neg =>
              by_cases h : i.val < 138801
              case pos =>
                have hir : i = (138800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138800
              case neg =>
                have hir : i = (138801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138801
      case neg =>
        by_cases h : i.val < 138808
        case pos =>
          by_cases h : i.val < 138805
          case pos =>
            by_cases h : i.val < 138803
            case pos =>
              have hir : i = (138802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138802
            case neg =>
              by_cases h : i.val < 138804
              case pos =>
                have hir : i = (138803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138803
              case neg =>
                have hir : i = (138804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138804
          case neg =>
            by_cases h : i.val < 138806
            case pos =>
              have hir : i = (138805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138805
            case neg =>
              by_cases h : i.val < 138807
              case pos =>
                have hir : i = (138806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138806
              case neg =>
                have hir : i = (138807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138807
        case neg =>
          by_cases h : i.val < 138811
          case pos =>
            by_cases h : i.val < 138809
            case pos =>
              have hir : i = (138808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138808
            case neg =>
              by_cases h : i.val < 138810
              case pos =>
                have hir : i = (138809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138809
              case neg =>
                have hir : i = (138810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138810
          case neg =>
            by_cases h : i.val < 138813
            case pos =>
              by_cases h : i.val < 138812
              case pos =>
                have hir : i = (138811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138811
              case neg =>
                have hir : i = (138812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138812
            case neg =>
              by_cases h : i.val < 138814
              case pos =>
                have hir : i = (138813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138813
              case neg =>
                have hir : i = (138814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138814
    case neg =>
      by_cases h : i.val < 138827
      case pos =>
        by_cases h : i.val < 138821
        case pos =>
          by_cases h : i.val < 138818
          case pos =>
            by_cases h : i.val < 138816
            case pos =>
              have hir : i = (138815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138815
            case neg =>
              by_cases h : i.val < 138817
              case pos =>
                have hir : i = (138816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138816
              case neg =>
                have hir : i = (138817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138817
          case neg =>
            by_cases h : i.val < 138819
            case pos =>
              have hir : i = (138818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138818
            case neg =>
              by_cases h : i.val < 138820
              case pos =>
                have hir : i = (138819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138819
              case neg =>
                have hir : i = (138820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138820
        case neg =>
          by_cases h : i.val < 138824
          case pos =>
            by_cases h : i.val < 138822
            case pos =>
              have hir : i = (138821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138821
            case neg =>
              by_cases h : i.val < 138823
              case pos =>
                have hir : i = (138822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138822
              case neg =>
                have hir : i = (138823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138823
          case neg =>
            by_cases h : i.val < 138825
            case pos =>
              have hir : i = (138824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138824
            case neg =>
              by_cases h : i.val < 138826
              case pos =>
                have hir : i = (138825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138825
              case neg =>
                have hir : i = (138826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138826
      case neg =>
        by_cases h : i.val < 138833
        case pos =>
          by_cases h : i.val < 138830
          case pos =>
            by_cases h : i.val < 138828
            case pos =>
              have hir : i = (138827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138827
            case neg =>
              by_cases h : i.val < 138829
              case pos =>
                have hir : i = (138828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138828
              case neg =>
                have hir : i = (138829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138829
          case neg =>
            by_cases h : i.val < 138831
            case pos =>
              have hir : i = (138830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138830
            case neg =>
              by_cases h : i.val < 138832
              case pos =>
                have hir : i = (138831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138831
              case neg =>
                have hir : i = (138832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138832
        case neg =>
          by_cases h : i.val < 138836
          case pos =>
            by_cases h : i.val < 138834
            case pos =>
              have hir : i = (138833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138833
            case neg =>
              by_cases h : i.val < 138835
              case pos =>
                have hir : i = (138834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138834
              case neg =>
                have hir : i = (138835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138835
          case neg =>
            by_cases h : i.val < 138838
            case pos =>
              by_cases h : i.val < 138837
              case pos =>
                have hir : i = (138836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138836
              case neg =>
                have hir : i = (138837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138837
            case neg =>
              by_cases h : i.val < 138839
              case pos =>
                have hir : i = (138838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138838
              case neg =>
                have hir : i = (138839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I051

/-- The complete scalar relation interval [138840,138940). -/
theorem I052 (i : Fin 149155) (hlo : 138840 ≤ i.val) (hhi : i.val < 138940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 138890
  case pos =>
    by_cases h : i.val < 138865
    case pos =>
      by_cases h : i.val < 138852
      case pos =>
        by_cases h : i.val < 138846
        case pos =>
          by_cases h : i.val < 138843
          case pos =>
            by_cases h : i.val < 138841
            case pos =>
              have hir : i = (138840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138840
            case neg =>
              by_cases h : i.val < 138842
              case pos =>
                have hir : i = (138841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138841
              case neg =>
                have hir : i = (138842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138842
          case neg =>
            by_cases h : i.val < 138844
            case pos =>
              have hir : i = (138843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138843
            case neg =>
              by_cases h : i.val < 138845
              case pos =>
                have hir : i = (138844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138844
              case neg =>
                have hir : i = (138845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138845
        case neg =>
          by_cases h : i.val < 138849
          case pos =>
            by_cases h : i.val < 138847
            case pos =>
              have hir : i = (138846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138846
            case neg =>
              by_cases h : i.val < 138848
              case pos =>
                have hir : i = (138847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138847
              case neg =>
                have hir : i = (138848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138848
          case neg =>
            by_cases h : i.val < 138850
            case pos =>
              have hir : i = (138849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138849
            case neg =>
              by_cases h : i.val < 138851
              case pos =>
                have hir : i = (138850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138850
              case neg =>
                have hir : i = (138851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138851
      case neg =>
        by_cases h : i.val < 138858
        case pos =>
          by_cases h : i.val < 138855
          case pos =>
            by_cases h : i.val < 138853
            case pos =>
              have hir : i = (138852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138852
            case neg =>
              by_cases h : i.val < 138854
              case pos =>
                have hir : i = (138853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138853
              case neg =>
                have hir : i = (138854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138854
          case neg =>
            by_cases h : i.val < 138856
            case pos =>
              have hir : i = (138855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138855
            case neg =>
              by_cases h : i.val < 138857
              case pos =>
                have hir : i = (138856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138856
              case neg =>
                have hir : i = (138857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138857
        case neg =>
          by_cases h : i.val < 138861
          case pos =>
            by_cases h : i.val < 138859
            case pos =>
              have hir : i = (138858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138858
            case neg =>
              by_cases h : i.val < 138860
              case pos =>
                have hir : i = (138859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138859
              case neg =>
                have hir : i = (138860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138860
          case neg =>
            by_cases h : i.val < 138863
            case pos =>
              by_cases h : i.val < 138862
              case pos =>
                have hir : i = (138861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138861
              case neg =>
                have hir : i = (138862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138862
            case neg =>
              by_cases h : i.val < 138864
              case pos =>
                have hir : i = (138863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138863
              case neg =>
                have hir : i = (138864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138864
    case neg =>
      by_cases h : i.val < 138877
      case pos =>
        by_cases h : i.val < 138871
        case pos =>
          by_cases h : i.val < 138868
          case pos =>
            by_cases h : i.val < 138866
            case pos =>
              have hir : i = (138865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138865
            case neg =>
              by_cases h : i.val < 138867
              case pos =>
                have hir : i = (138866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138866
              case neg =>
                have hir : i = (138867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138867
          case neg =>
            by_cases h : i.val < 138869
            case pos =>
              have hir : i = (138868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138868
            case neg =>
              by_cases h : i.val < 138870
              case pos =>
                have hir : i = (138869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138869
              case neg =>
                have hir : i = (138870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138870
        case neg =>
          by_cases h : i.val < 138874
          case pos =>
            by_cases h : i.val < 138872
            case pos =>
              have hir : i = (138871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138871
            case neg =>
              by_cases h : i.val < 138873
              case pos =>
                have hir : i = (138872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138872
              case neg =>
                have hir : i = (138873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138873
          case neg =>
            by_cases h : i.val < 138875
            case pos =>
              have hir : i = (138874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138874
            case neg =>
              by_cases h : i.val < 138876
              case pos =>
                have hir : i = (138875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138875
              case neg =>
                have hir : i = (138876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138876
      case neg =>
        by_cases h : i.val < 138883
        case pos =>
          by_cases h : i.val < 138880
          case pos =>
            by_cases h : i.val < 138878
            case pos =>
              have hir : i = (138877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138877
            case neg =>
              by_cases h : i.val < 138879
              case pos =>
                have hir : i = (138878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138878
              case neg =>
                have hir : i = (138879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138879
          case neg =>
            by_cases h : i.val < 138881
            case pos =>
              have hir : i = (138880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138880
            case neg =>
              by_cases h : i.val < 138882
              case pos =>
                have hir : i = (138881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138881
              case neg =>
                have hir : i = (138882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138882
        case neg =>
          by_cases h : i.val < 138886
          case pos =>
            by_cases h : i.val < 138884
            case pos =>
              have hir : i = (138883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138883
            case neg =>
              by_cases h : i.val < 138885
              case pos =>
                have hir : i = (138884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138884
              case neg =>
                have hir : i = (138885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138885
          case neg =>
            by_cases h : i.val < 138888
            case pos =>
              by_cases h : i.val < 138887
              case pos =>
                have hir : i = (138886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138886
              case neg =>
                have hir : i = (138887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138887
            case neg =>
              by_cases h : i.val < 138889
              case pos =>
                have hir : i = (138888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138888
              case neg =>
                have hir : i = (138889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138889
  case neg =>
    by_cases h : i.val < 138915
    case pos =>
      by_cases h : i.val < 138902
      case pos =>
        by_cases h : i.val < 138896
        case pos =>
          by_cases h : i.val < 138893
          case pos =>
            by_cases h : i.val < 138891
            case pos =>
              have hir : i = (138890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138890
            case neg =>
              by_cases h : i.val < 138892
              case pos =>
                have hir : i = (138891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138891
              case neg =>
                have hir : i = (138892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138892
          case neg =>
            by_cases h : i.val < 138894
            case pos =>
              have hir : i = (138893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138893
            case neg =>
              by_cases h : i.val < 138895
              case pos =>
                have hir : i = (138894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138894
              case neg =>
                have hir : i = (138895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138895
        case neg =>
          by_cases h : i.val < 138899
          case pos =>
            by_cases h : i.val < 138897
            case pos =>
              have hir : i = (138896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138896
            case neg =>
              by_cases h : i.val < 138898
              case pos =>
                have hir : i = (138897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138897
              case neg =>
                have hir : i = (138898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138898
          case neg =>
            by_cases h : i.val < 138900
            case pos =>
              have hir : i = (138899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138899
            case neg =>
              by_cases h : i.val < 138901
              case pos =>
                have hir : i = (138900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138900
              case neg =>
                have hir : i = (138901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138901
      case neg =>
        by_cases h : i.val < 138908
        case pos =>
          by_cases h : i.val < 138905
          case pos =>
            by_cases h : i.val < 138903
            case pos =>
              have hir : i = (138902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138902
            case neg =>
              by_cases h : i.val < 138904
              case pos =>
                have hir : i = (138903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138903
              case neg =>
                have hir : i = (138904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138904
          case neg =>
            by_cases h : i.val < 138906
            case pos =>
              have hir : i = (138905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138905
            case neg =>
              by_cases h : i.val < 138907
              case pos =>
                have hir : i = (138906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138906
              case neg =>
                have hir : i = (138907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138907
        case neg =>
          by_cases h : i.val < 138911
          case pos =>
            by_cases h : i.val < 138909
            case pos =>
              have hir : i = (138908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138908
            case neg =>
              by_cases h : i.val < 138910
              case pos =>
                have hir : i = (138909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138909
              case neg =>
                have hir : i = (138910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138910
          case neg =>
            by_cases h : i.val < 138913
            case pos =>
              by_cases h : i.val < 138912
              case pos =>
                have hir : i = (138911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138911
              case neg =>
                have hir : i = (138912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138912
            case neg =>
              by_cases h : i.val < 138914
              case pos =>
                have hir : i = (138913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138913
              case neg =>
                have hir : i = (138914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138914
    case neg =>
      by_cases h : i.val < 138927
      case pos =>
        by_cases h : i.val < 138921
        case pos =>
          by_cases h : i.val < 138918
          case pos =>
            by_cases h : i.val < 138916
            case pos =>
              have hir : i = (138915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138915
            case neg =>
              by_cases h : i.val < 138917
              case pos =>
                have hir : i = (138916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138916
              case neg =>
                have hir : i = (138917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138917
          case neg =>
            by_cases h : i.val < 138919
            case pos =>
              have hir : i = (138918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138918
            case neg =>
              by_cases h : i.val < 138920
              case pos =>
                have hir : i = (138919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138919
              case neg =>
                have hir : i = (138920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138920
        case neg =>
          by_cases h : i.val < 138924
          case pos =>
            by_cases h : i.val < 138922
            case pos =>
              have hir : i = (138921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138921
            case neg =>
              by_cases h : i.val < 138923
              case pos =>
                have hir : i = (138922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138922
              case neg =>
                have hir : i = (138923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138923
          case neg =>
            by_cases h : i.val < 138925
            case pos =>
              have hir : i = (138924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138924
            case neg =>
              by_cases h : i.val < 138926
              case pos =>
                have hir : i = (138925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138925
              case neg =>
                have hir : i = (138926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138926
      case neg =>
        by_cases h : i.val < 138933
        case pos =>
          by_cases h : i.val < 138930
          case pos =>
            by_cases h : i.val < 138928
            case pos =>
              have hir : i = (138927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138927
            case neg =>
              by_cases h : i.val < 138929
              case pos =>
                have hir : i = (138928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138928
              case neg =>
                have hir : i = (138929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138929
          case neg =>
            by_cases h : i.val < 138931
            case pos =>
              have hir : i = (138930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138930
            case neg =>
              by_cases h : i.val < 138932
              case pos =>
                have hir : i = (138931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138931
              case neg =>
                have hir : i = (138932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138932
        case neg =>
          by_cases h : i.val < 138936
          case pos =>
            by_cases h : i.val < 138934
            case pos =>
              have hir : i = (138933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138933
            case neg =>
              by_cases h : i.val < 138935
              case pos =>
                have hir : i = (138934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138934
              case neg =>
                have hir : i = (138935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138935
          case neg =>
            by_cases h : i.val < 138938
            case pos =>
              by_cases h : i.val < 138937
              case pos =>
                have hir : i = (138936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138936
              case neg =>
                have hir : i = (138937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138937
            case neg =>
              by_cases h : i.val < 138939
              case pos =>
                have hir : i = (138938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138938
              case neg =>
                have hir : i = (138939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I052

/-- The complete scalar relation interval [138940,139040). -/
theorem I053 (i : Fin 149155) (hlo : 138940 ≤ i.val) (hhi : i.val < 139040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 138990
  case pos =>
    by_cases h : i.val < 138965
    case pos =>
      by_cases h : i.val < 138952
      case pos =>
        by_cases h : i.val < 138946
        case pos =>
          by_cases h : i.val < 138943
          case pos =>
            by_cases h : i.val < 138941
            case pos =>
              have hir : i = (138940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138940
            case neg =>
              by_cases h : i.val < 138942
              case pos =>
                have hir : i = (138941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138941
              case neg =>
                have hir : i = (138942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138942
          case neg =>
            by_cases h : i.val < 138944
            case pos =>
              have hir : i = (138943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138943
            case neg =>
              by_cases h : i.val < 138945
              case pos =>
                have hir : i = (138944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138944
              case neg =>
                have hir : i = (138945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138945
        case neg =>
          by_cases h : i.val < 138949
          case pos =>
            by_cases h : i.val < 138947
            case pos =>
              have hir : i = (138946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138946
            case neg =>
              by_cases h : i.val < 138948
              case pos =>
                have hir : i = (138947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138947
              case neg =>
                have hir : i = (138948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138948
          case neg =>
            by_cases h : i.val < 138950
            case pos =>
              have hir : i = (138949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138949
            case neg =>
              by_cases h : i.val < 138951
              case pos =>
                have hir : i = (138950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138950
              case neg =>
                have hir : i = (138951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138951
      case neg =>
        by_cases h : i.val < 138958
        case pos =>
          by_cases h : i.val < 138955
          case pos =>
            by_cases h : i.val < 138953
            case pos =>
              have hir : i = (138952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138952
            case neg =>
              by_cases h : i.val < 138954
              case pos =>
                have hir : i = (138953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138953
              case neg =>
                have hir : i = (138954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138954
          case neg =>
            by_cases h : i.val < 138956
            case pos =>
              have hir : i = (138955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138955
            case neg =>
              by_cases h : i.val < 138957
              case pos =>
                have hir : i = (138956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138956
              case neg =>
                have hir : i = (138957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138957
        case neg =>
          by_cases h : i.val < 138961
          case pos =>
            by_cases h : i.val < 138959
            case pos =>
              have hir : i = (138958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138958
            case neg =>
              by_cases h : i.val < 138960
              case pos =>
                have hir : i = (138959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138959
              case neg =>
                have hir : i = (138960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138960
          case neg =>
            by_cases h : i.val < 138963
            case pos =>
              by_cases h : i.val < 138962
              case pos =>
                have hir : i = (138961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138961
              case neg =>
                have hir : i = (138962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138962
            case neg =>
              by_cases h : i.val < 138964
              case pos =>
                have hir : i = (138963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138963
              case neg =>
                have hir : i = (138964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138964
    case neg =>
      by_cases h : i.val < 138977
      case pos =>
        by_cases h : i.val < 138971
        case pos =>
          by_cases h : i.val < 138968
          case pos =>
            by_cases h : i.val < 138966
            case pos =>
              have hir : i = (138965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138965
            case neg =>
              by_cases h : i.val < 138967
              case pos =>
                have hir : i = (138966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138966
              case neg =>
                have hir : i = (138967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138967
          case neg =>
            by_cases h : i.val < 138969
            case pos =>
              have hir : i = (138968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138968
            case neg =>
              by_cases h : i.val < 138970
              case pos =>
                have hir : i = (138969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138969
              case neg =>
                have hir : i = (138970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138970
        case neg =>
          by_cases h : i.val < 138974
          case pos =>
            by_cases h : i.val < 138972
            case pos =>
              have hir : i = (138971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138971
            case neg =>
              by_cases h : i.val < 138973
              case pos =>
                have hir : i = (138972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138972
              case neg =>
                have hir : i = (138973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138973
          case neg =>
            by_cases h : i.val < 138975
            case pos =>
              have hir : i = (138974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138974
            case neg =>
              by_cases h : i.val < 138976
              case pos =>
                have hir : i = (138975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138975
              case neg =>
                have hir : i = (138976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138976
      case neg =>
        by_cases h : i.val < 138983
        case pos =>
          by_cases h : i.val < 138980
          case pos =>
            by_cases h : i.val < 138978
            case pos =>
              have hir : i = (138977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138977
            case neg =>
              by_cases h : i.val < 138979
              case pos =>
                have hir : i = (138978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138978
              case neg =>
                have hir : i = (138979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138979
          case neg =>
            by_cases h : i.val < 138981
            case pos =>
              have hir : i = (138980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138980
            case neg =>
              by_cases h : i.val < 138982
              case pos =>
                have hir : i = (138981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138981
              case neg =>
                have hir : i = (138982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138982
        case neg =>
          by_cases h : i.val < 138986
          case pos =>
            by_cases h : i.val < 138984
            case pos =>
              have hir : i = (138983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138983
            case neg =>
              by_cases h : i.val < 138985
              case pos =>
                have hir : i = (138984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138984
              case neg =>
                have hir : i = (138985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138985
          case neg =>
            by_cases h : i.val < 138988
            case pos =>
              by_cases h : i.val < 138987
              case pos =>
                have hir : i = (138986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138986
              case neg =>
                have hir : i = (138987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138987
            case neg =>
              by_cases h : i.val < 138989
              case pos =>
                have hir : i = (138988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138988
              case neg =>
                have hir : i = (138989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138989
  case neg =>
    by_cases h : i.val < 139015
    case pos =>
      by_cases h : i.val < 139002
      case pos =>
        by_cases h : i.val < 138996
        case pos =>
          by_cases h : i.val < 138993
          case pos =>
            by_cases h : i.val < 138991
            case pos =>
              have hir : i = (138990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138990
            case neg =>
              by_cases h : i.val < 138992
              case pos =>
                have hir : i = (138991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138991
              case neg =>
                have hir : i = (138992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138992
          case neg =>
            by_cases h : i.val < 138994
            case pos =>
              have hir : i = (138993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138993
            case neg =>
              by_cases h : i.val < 138995
              case pos =>
                have hir : i = (138994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138994
              case neg =>
                have hir : i = (138995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138995
        case neg =>
          by_cases h : i.val < 138999
          case pos =>
            by_cases h : i.val < 138997
            case pos =>
              have hir : i = (138996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138996
            case neg =>
              by_cases h : i.val < 138998
              case pos =>
                have hir : i = (138997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138997
              case neg =>
                have hir : i = (138998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138998
          case neg =>
            by_cases h : i.val < 139000
            case pos =>
              have hir : i = (138999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138999
            case neg =>
              by_cases h : i.val < 139001
              case pos =>
                have hir : i = (139000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139000
              case neg =>
                have hir : i = (139001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139001
      case neg =>
        by_cases h : i.val < 139008
        case pos =>
          by_cases h : i.val < 139005
          case pos =>
            by_cases h : i.val < 139003
            case pos =>
              have hir : i = (139002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139002
            case neg =>
              by_cases h : i.val < 139004
              case pos =>
                have hir : i = (139003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139003
              case neg =>
                have hir : i = (139004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139004
          case neg =>
            by_cases h : i.val < 139006
            case pos =>
              have hir : i = (139005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139005
            case neg =>
              by_cases h : i.val < 139007
              case pos =>
                have hir : i = (139006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139006
              case neg =>
                have hir : i = (139007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139007
        case neg =>
          by_cases h : i.val < 139011
          case pos =>
            by_cases h : i.val < 139009
            case pos =>
              have hir : i = (139008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139008
            case neg =>
              by_cases h : i.val < 139010
              case pos =>
                have hir : i = (139009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139009
              case neg =>
                have hir : i = (139010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139010
          case neg =>
            by_cases h : i.val < 139013
            case pos =>
              by_cases h : i.val < 139012
              case pos =>
                have hir : i = (139011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139011
              case neg =>
                have hir : i = (139012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139012
            case neg =>
              by_cases h : i.val < 139014
              case pos =>
                have hir : i = (139013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139013
              case neg =>
                have hir : i = (139014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139014
    case neg =>
      by_cases h : i.val < 139027
      case pos =>
        by_cases h : i.val < 139021
        case pos =>
          by_cases h : i.val < 139018
          case pos =>
            by_cases h : i.val < 139016
            case pos =>
              have hir : i = (139015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139015
            case neg =>
              by_cases h : i.val < 139017
              case pos =>
                have hir : i = (139016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139016
              case neg =>
                have hir : i = (139017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139017
          case neg =>
            by_cases h : i.val < 139019
            case pos =>
              have hir : i = (139018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139018
            case neg =>
              by_cases h : i.val < 139020
              case pos =>
                have hir : i = (139019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139019
              case neg =>
                have hir : i = (139020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139020
        case neg =>
          by_cases h : i.val < 139024
          case pos =>
            by_cases h : i.val < 139022
            case pos =>
              have hir : i = (139021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139021
            case neg =>
              by_cases h : i.val < 139023
              case pos =>
                have hir : i = (139022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139022
              case neg =>
                have hir : i = (139023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139023
          case neg =>
            by_cases h : i.val < 139025
            case pos =>
              have hir : i = (139024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139024
            case neg =>
              by_cases h : i.val < 139026
              case pos =>
                have hir : i = (139025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139025
              case neg =>
                have hir : i = (139026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139026
      case neg =>
        by_cases h : i.val < 139033
        case pos =>
          by_cases h : i.val < 139030
          case pos =>
            by_cases h : i.val < 139028
            case pos =>
              have hir : i = (139027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139027
            case neg =>
              by_cases h : i.val < 139029
              case pos =>
                have hir : i = (139028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139028
              case neg =>
                have hir : i = (139029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139029
          case neg =>
            by_cases h : i.val < 139031
            case pos =>
              have hir : i = (139030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139030
            case neg =>
              by_cases h : i.val < 139032
              case pos =>
                have hir : i = (139031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139031
              case neg =>
                have hir : i = (139032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139032
        case neg =>
          by_cases h : i.val < 139036
          case pos =>
            by_cases h : i.val < 139034
            case pos =>
              have hir : i = (139033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139033
            case neg =>
              by_cases h : i.val < 139035
              case pos =>
                have hir : i = (139034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139034
              case neg =>
                have hir : i = (139035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139035
          case neg =>
            by_cases h : i.val < 139038
            case pos =>
              by_cases h : i.val < 139037
              case pos =>
                have hir : i = (139036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139036
              case neg =>
                have hir : i = (139037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139037
            case neg =>
              by_cases h : i.val < 139039
              case pos =>
                have hir : i = (139038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139038
              case neg =>
                have hir : i = (139039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I053

/-- The complete scalar relation interval [139040,139140). -/
theorem I054 (i : Fin 149155) (hlo : 139040 ≤ i.val) (hhi : i.val < 139140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 139090
  case pos =>
    by_cases h : i.val < 139065
    case pos =>
      by_cases h : i.val < 139052
      case pos =>
        by_cases h : i.val < 139046
        case pos =>
          by_cases h : i.val < 139043
          case pos =>
            by_cases h : i.val < 139041
            case pos =>
              have hir : i = (139040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139040
            case neg =>
              by_cases h : i.val < 139042
              case pos =>
                have hir : i = (139041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139041
              case neg =>
                have hir : i = (139042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139042
          case neg =>
            by_cases h : i.val < 139044
            case pos =>
              have hir : i = (139043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139043
            case neg =>
              by_cases h : i.val < 139045
              case pos =>
                have hir : i = (139044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139044
              case neg =>
                have hir : i = (139045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139045
        case neg =>
          by_cases h : i.val < 139049
          case pos =>
            by_cases h : i.val < 139047
            case pos =>
              have hir : i = (139046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139046
            case neg =>
              by_cases h : i.val < 139048
              case pos =>
                have hir : i = (139047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139047
              case neg =>
                have hir : i = (139048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139048
          case neg =>
            by_cases h : i.val < 139050
            case pos =>
              have hir : i = (139049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139049
            case neg =>
              by_cases h : i.val < 139051
              case pos =>
                have hir : i = (139050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139050
              case neg =>
                have hir : i = (139051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139051
      case neg =>
        by_cases h : i.val < 139058
        case pos =>
          by_cases h : i.val < 139055
          case pos =>
            by_cases h : i.val < 139053
            case pos =>
              have hir : i = (139052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139052
            case neg =>
              by_cases h : i.val < 139054
              case pos =>
                have hir : i = (139053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139053
              case neg =>
                have hir : i = (139054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139054
          case neg =>
            by_cases h : i.val < 139056
            case pos =>
              have hir : i = (139055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139055
            case neg =>
              by_cases h : i.val < 139057
              case pos =>
                have hir : i = (139056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139056
              case neg =>
                have hir : i = (139057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139057
        case neg =>
          by_cases h : i.val < 139061
          case pos =>
            by_cases h : i.val < 139059
            case pos =>
              have hir : i = (139058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139058
            case neg =>
              by_cases h : i.val < 139060
              case pos =>
                have hir : i = (139059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139059
              case neg =>
                have hir : i = (139060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139060
          case neg =>
            by_cases h : i.val < 139063
            case pos =>
              by_cases h : i.val < 139062
              case pos =>
                have hir : i = (139061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139061
              case neg =>
                have hir : i = (139062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139062
            case neg =>
              by_cases h : i.val < 139064
              case pos =>
                have hir : i = (139063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139063
              case neg =>
                have hir : i = (139064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139064
    case neg =>
      by_cases h : i.val < 139077
      case pos =>
        by_cases h : i.val < 139071
        case pos =>
          by_cases h : i.val < 139068
          case pos =>
            by_cases h : i.val < 139066
            case pos =>
              have hir : i = (139065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139065
            case neg =>
              by_cases h : i.val < 139067
              case pos =>
                have hir : i = (139066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139066
              case neg =>
                have hir : i = (139067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139067
          case neg =>
            by_cases h : i.val < 139069
            case pos =>
              have hir : i = (139068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139068
            case neg =>
              by_cases h : i.val < 139070
              case pos =>
                have hir : i = (139069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139069
              case neg =>
                have hir : i = (139070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139070
        case neg =>
          by_cases h : i.val < 139074
          case pos =>
            by_cases h : i.val < 139072
            case pos =>
              have hir : i = (139071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139071
            case neg =>
              by_cases h : i.val < 139073
              case pos =>
                have hir : i = (139072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139072
              case neg =>
                have hir : i = (139073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139073
          case neg =>
            by_cases h : i.val < 139075
            case pos =>
              have hir : i = (139074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139074
            case neg =>
              by_cases h : i.val < 139076
              case pos =>
                have hir : i = (139075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139075
              case neg =>
                have hir : i = (139076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139076
      case neg =>
        by_cases h : i.val < 139083
        case pos =>
          by_cases h : i.val < 139080
          case pos =>
            by_cases h : i.val < 139078
            case pos =>
              have hir : i = (139077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139077
            case neg =>
              by_cases h : i.val < 139079
              case pos =>
                have hir : i = (139078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139078
              case neg =>
                have hir : i = (139079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139079
          case neg =>
            by_cases h : i.val < 139081
            case pos =>
              have hir : i = (139080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139080
            case neg =>
              by_cases h : i.val < 139082
              case pos =>
                have hir : i = (139081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139081
              case neg =>
                have hir : i = (139082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139082
        case neg =>
          by_cases h : i.val < 139086
          case pos =>
            by_cases h : i.val < 139084
            case pos =>
              have hir : i = (139083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139083
            case neg =>
              by_cases h : i.val < 139085
              case pos =>
                have hir : i = (139084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139084
              case neg =>
                have hir : i = (139085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139085
          case neg =>
            by_cases h : i.val < 139088
            case pos =>
              by_cases h : i.val < 139087
              case pos =>
                have hir : i = (139086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139086
              case neg =>
                have hir : i = (139087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139087
            case neg =>
              by_cases h : i.val < 139089
              case pos =>
                have hir : i = (139088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139088
              case neg =>
                have hir : i = (139089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139089
  case neg =>
    by_cases h : i.val < 139115
    case pos =>
      by_cases h : i.val < 139102
      case pos =>
        by_cases h : i.val < 139096
        case pos =>
          by_cases h : i.val < 139093
          case pos =>
            by_cases h : i.val < 139091
            case pos =>
              have hir : i = (139090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139090
            case neg =>
              by_cases h : i.val < 139092
              case pos =>
                have hir : i = (139091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139091
              case neg =>
                have hir : i = (139092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139092
          case neg =>
            by_cases h : i.val < 139094
            case pos =>
              have hir : i = (139093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139093
            case neg =>
              by_cases h : i.val < 139095
              case pos =>
                have hir : i = (139094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139094
              case neg =>
                have hir : i = (139095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139095
        case neg =>
          by_cases h : i.val < 139099
          case pos =>
            by_cases h : i.val < 139097
            case pos =>
              have hir : i = (139096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139096
            case neg =>
              by_cases h : i.val < 139098
              case pos =>
                have hir : i = (139097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139097
              case neg =>
                have hir : i = (139098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139098
          case neg =>
            by_cases h : i.val < 139100
            case pos =>
              have hir : i = (139099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139099
            case neg =>
              by_cases h : i.val < 139101
              case pos =>
                have hir : i = (139100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139100
              case neg =>
                have hir : i = (139101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139101
      case neg =>
        by_cases h : i.val < 139108
        case pos =>
          by_cases h : i.val < 139105
          case pos =>
            by_cases h : i.val < 139103
            case pos =>
              have hir : i = (139102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139102
            case neg =>
              by_cases h : i.val < 139104
              case pos =>
                have hir : i = (139103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139103
              case neg =>
                have hir : i = (139104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139104
          case neg =>
            by_cases h : i.val < 139106
            case pos =>
              have hir : i = (139105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139105
            case neg =>
              by_cases h : i.val < 139107
              case pos =>
                have hir : i = (139106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139106
              case neg =>
                have hir : i = (139107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139107
        case neg =>
          by_cases h : i.val < 139111
          case pos =>
            by_cases h : i.val < 139109
            case pos =>
              have hir : i = (139108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139108
            case neg =>
              by_cases h : i.val < 139110
              case pos =>
                have hir : i = (139109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139109
              case neg =>
                have hir : i = (139110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139110
          case neg =>
            by_cases h : i.val < 139113
            case pos =>
              by_cases h : i.val < 139112
              case pos =>
                have hir : i = (139111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139111
              case neg =>
                have hir : i = (139112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139112
            case neg =>
              by_cases h : i.val < 139114
              case pos =>
                have hir : i = (139113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139113
              case neg =>
                have hir : i = (139114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139114
    case neg =>
      by_cases h : i.val < 139127
      case pos =>
        by_cases h : i.val < 139121
        case pos =>
          by_cases h : i.val < 139118
          case pos =>
            by_cases h : i.val < 139116
            case pos =>
              have hir : i = (139115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139115
            case neg =>
              by_cases h : i.val < 139117
              case pos =>
                have hir : i = (139116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139116
              case neg =>
                have hir : i = (139117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139117
          case neg =>
            by_cases h : i.val < 139119
            case pos =>
              have hir : i = (139118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139118
            case neg =>
              by_cases h : i.val < 139120
              case pos =>
                have hir : i = (139119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139119
              case neg =>
                have hir : i = (139120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139120
        case neg =>
          by_cases h : i.val < 139124
          case pos =>
            by_cases h : i.val < 139122
            case pos =>
              have hir : i = (139121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139121
            case neg =>
              by_cases h : i.val < 139123
              case pos =>
                have hir : i = (139122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139122
              case neg =>
                have hir : i = (139123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139123
          case neg =>
            by_cases h : i.val < 139125
            case pos =>
              have hir : i = (139124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139124
            case neg =>
              by_cases h : i.val < 139126
              case pos =>
                have hir : i = (139125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139125
              case neg =>
                have hir : i = (139126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139126
      case neg =>
        by_cases h : i.val < 139133
        case pos =>
          by_cases h : i.val < 139130
          case pos =>
            by_cases h : i.val < 139128
            case pos =>
              have hir : i = (139127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139127
            case neg =>
              by_cases h : i.val < 139129
              case pos =>
                have hir : i = (139128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139128
              case neg =>
                have hir : i = (139129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139129
          case neg =>
            by_cases h : i.val < 139131
            case pos =>
              have hir : i = (139130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139130
            case neg =>
              by_cases h : i.val < 139132
              case pos =>
                have hir : i = (139131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139131
              case neg =>
                have hir : i = (139132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139132
        case neg =>
          by_cases h : i.val < 139136
          case pos =>
            by_cases h : i.val < 139134
            case pos =>
              have hir : i = (139133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139133
            case neg =>
              by_cases h : i.val < 139135
              case pos =>
                have hir : i = (139134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139134
              case neg =>
                have hir : i = (139135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139135
          case neg =>
            by_cases h : i.val < 139138
            case pos =>
              by_cases h : i.val < 139137
              case pos =>
                have hir : i = (139136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139136
              case neg =>
                have hir : i = (139137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139137
            case neg =>
              by_cases h : i.val < 139139
              case pos =>
                have hir : i = (139138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139138
              case neg =>
                have hir : i = (139139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I054

/-- The complete scalar relation interval [139140,139240). -/
theorem I055 (i : Fin 149155) (hlo : 139140 ≤ i.val) (hhi : i.val < 139240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 139190
  case pos =>
    by_cases h : i.val < 139165
    case pos =>
      by_cases h : i.val < 139152
      case pos =>
        by_cases h : i.val < 139146
        case pos =>
          by_cases h : i.val < 139143
          case pos =>
            by_cases h : i.val < 139141
            case pos =>
              have hir : i = (139140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139140
            case neg =>
              by_cases h : i.val < 139142
              case pos =>
                have hir : i = (139141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139141
              case neg =>
                have hir : i = (139142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139142
          case neg =>
            by_cases h : i.val < 139144
            case pos =>
              have hir : i = (139143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139143
            case neg =>
              by_cases h : i.val < 139145
              case pos =>
                have hir : i = (139144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139144
              case neg =>
                have hir : i = (139145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139145
        case neg =>
          by_cases h : i.val < 139149
          case pos =>
            by_cases h : i.val < 139147
            case pos =>
              have hir : i = (139146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139146
            case neg =>
              by_cases h : i.val < 139148
              case pos =>
                have hir : i = (139147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139147
              case neg =>
                have hir : i = (139148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139148
          case neg =>
            by_cases h : i.val < 139150
            case pos =>
              have hir : i = (139149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139149
            case neg =>
              by_cases h : i.val < 139151
              case pos =>
                have hir : i = (139150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139150
              case neg =>
                have hir : i = (139151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139151
      case neg =>
        by_cases h : i.val < 139158
        case pos =>
          by_cases h : i.val < 139155
          case pos =>
            by_cases h : i.val < 139153
            case pos =>
              have hir : i = (139152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139152
            case neg =>
              by_cases h : i.val < 139154
              case pos =>
                have hir : i = (139153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139153
              case neg =>
                have hir : i = (139154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139154
          case neg =>
            by_cases h : i.val < 139156
            case pos =>
              have hir : i = (139155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139155
            case neg =>
              by_cases h : i.val < 139157
              case pos =>
                have hir : i = (139156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139156
              case neg =>
                have hir : i = (139157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139157
        case neg =>
          by_cases h : i.val < 139161
          case pos =>
            by_cases h : i.val < 139159
            case pos =>
              have hir : i = (139158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139158
            case neg =>
              by_cases h : i.val < 139160
              case pos =>
                have hir : i = (139159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139159
              case neg =>
                have hir : i = (139160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139160
          case neg =>
            by_cases h : i.val < 139163
            case pos =>
              by_cases h : i.val < 139162
              case pos =>
                have hir : i = (139161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139161
              case neg =>
                have hir : i = (139162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139162
            case neg =>
              by_cases h : i.val < 139164
              case pos =>
                have hir : i = (139163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139163
              case neg =>
                have hir : i = (139164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139164
    case neg =>
      by_cases h : i.val < 139177
      case pos =>
        by_cases h : i.val < 139171
        case pos =>
          by_cases h : i.val < 139168
          case pos =>
            by_cases h : i.val < 139166
            case pos =>
              have hir : i = (139165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139165
            case neg =>
              by_cases h : i.val < 139167
              case pos =>
                have hir : i = (139166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139166
              case neg =>
                have hir : i = (139167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139167
          case neg =>
            by_cases h : i.val < 139169
            case pos =>
              have hir : i = (139168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139168
            case neg =>
              by_cases h : i.val < 139170
              case pos =>
                have hir : i = (139169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139169
              case neg =>
                have hir : i = (139170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139170
        case neg =>
          by_cases h : i.val < 139174
          case pos =>
            by_cases h : i.val < 139172
            case pos =>
              have hir : i = (139171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139171
            case neg =>
              by_cases h : i.val < 139173
              case pos =>
                have hir : i = (139172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139172
              case neg =>
                have hir : i = (139173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139173
          case neg =>
            by_cases h : i.val < 139175
            case pos =>
              have hir : i = (139174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139174
            case neg =>
              by_cases h : i.val < 139176
              case pos =>
                have hir : i = (139175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139175
              case neg =>
                have hir : i = (139176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139176
      case neg =>
        by_cases h : i.val < 139183
        case pos =>
          by_cases h : i.val < 139180
          case pos =>
            by_cases h : i.val < 139178
            case pos =>
              have hir : i = (139177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139177
            case neg =>
              by_cases h : i.val < 139179
              case pos =>
                have hir : i = (139178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139178
              case neg =>
                have hir : i = (139179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139179
          case neg =>
            by_cases h : i.val < 139181
            case pos =>
              have hir : i = (139180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139180
            case neg =>
              by_cases h : i.val < 139182
              case pos =>
                have hir : i = (139181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139181
              case neg =>
                have hir : i = (139182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139182
        case neg =>
          by_cases h : i.val < 139186
          case pos =>
            by_cases h : i.val < 139184
            case pos =>
              have hir : i = (139183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139183
            case neg =>
              by_cases h : i.val < 139185
              case pos =>
                have hir : i = (139184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139184
              case neg =>
                have hir : i = (139185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139185
          case neg =>
            by_cases h : i.val < 139188
            case pos =>
              by_cases h : i.val < 139187
              case pos =>
                have hir : i = (139186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139186
              case neg =>
                have hir : i = (139187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139187
            case neg =>
              by_cases h : i.val < 139189
              case pos =>
                have hir : i = (139188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139188
              case neg =>
                have hir : i = (139189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139189
  case neg =>
    by_cases h : i.val < 139215
    case pos =>
      by_cases h : i.val < 139202
      case pos =>
        by_cases h : i.val < 139196
        case pos =>
          by_cases h : i.val < 139193
          case pos =>
            by_cases h : i.val < 139191
            case pos =>
              have hir : i = (139190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139190
            case neg =>
              by_cases h : i.val < 139192
              case pos =>
                have hir : i = (139191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139191
              case neg =>
                have hir : i = (139192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139192
          case neg =>
            by_cases h : i.val < 139194
            case pos =>
              have hir : i = (139193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139193
            case neg =>
              by_cases h : i.val < 139195
              case pos =>
                have hir : i = (139194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139194
              case neg =>
                have hir : i = (139195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139195
        case neg =>
          by_cases h : i.val < 139199
          case pos =>
            by_cases h : i.val < 139197
            case pos =>
              have hir : i = (139196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139196
            case neg =>
              by_cases h : i.val < 139198
              case pos =>
                have hir : i = (139197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139197
              case neg =>
                have hir : i = (139198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139198
          case neg =>
            by_cases h : i.val < 139200
            case pos =>
              have hir : i = (139199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139199
            case neg =>
              by_cases h : i.val < 139201
              case pos =>
                have hir : i = (139200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139200
              case neg =>
                have hir : i = (139201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139201
      case neg =>
        by_cases h : i.val < 139208
        case pos =>
          by_cases h : i.val < 139205
          case pos =>
            by_cases h : i.val < 139203
            case pos =>
              have hir : i = (139202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139202
            case neg =>
              by_cases h : i.val < 139204
              case pos =>
                have hir : i = (139203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139203
              case neg =>
                have hir : i = (139204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139204
          case neg =>
            by_cases h : i.val < 139206
            case pos =>
              have hir : i = (139205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139205
            case neg =>
              by_cases h : i.val < 139207
              case pos =>
                have hir : i = (139206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139206
              case neg =>
                have hir : i = (139207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139207
        case neg =>
          by_cases h : i.val < 139211
          case pos =>
            by_cases h : i.val < 139209
            case pos =>
              have hir : i = (139208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139208
            case neg =>
              by_cases h : i.val < 139210
              case pos =>
                have hir : i = (139209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139209
              case neg =>
                have hir : i = (139210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139210
          case neg =>
            by_cases h : i.val < 139213
            case pos =>
              by_cases h : i.val < 139212
              case pos =>
                have hir : i = (139211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139211
              case neg =>
                have hir : i = (139212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139212
            case neg =>
              by_cases h : i.val < 139214
              case pos =>
                have hir : i = (139213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139213
              case neg =>
                have hir : i = (139214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139214
    case neg =>
      by_cases h : i.val < 139227
      case pos =>
        by_cases h : i.val < 139221
        case pos =>
          by_cases h : i.val < 139218
          case pos =>
            by_cases h : i.val < 139216
            case pos =>
              have hir : i = (139215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139215
            case neg =>
              by_cases h : i.val < 139217
              case pos =>
                have hir : i = (139216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139216
              case neg =>
                have hir : i = (139217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139217
          case neg =>
            by_cases h : i.val < 139219
            case pos =>
              have hir : i = (139218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139218
            case neg =>
              by_cases h : i.val < 139220
              case pos =>
                have hir : i = (139219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139219
              case neg =>
                have hir : i = (139220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139220
        case neg =>
          by_cases h : i.val < 139224
          case pos =>
            by_cases h : i.val < 139222
            case pos =>
              have hir : i = (139221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139221
            case neg =>
              by_cases h : i.val < 139223
              case pos =>
                have hir : i = (139222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139222
              case neg =>
                have hir : i = (139223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139223
          case neg =>
            by_cases h : i.val < 139225
            case pos =>
              have hir : i = (139224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139224
            case neg =>
              by_cases h : i.val < 139226
              case pos =>
                have hir : i = (139225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139225
              case neg =>
                have hir : i = (139226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139226
      case neg =>
        by_cases h : i.val < 139233
        case pos =>
          by_cases h : i.val < 139230
          case pos =>
            by_cases h : i.val < 139228
            case pos =>
              have hir : i = (139227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139227
            case neg =>
              by_cases h : i.val < 139229
              case pos =>
                have hir : i = (139228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139228
              case neg =>
                have hir : i = (139229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139229
          case neg =>
            by_cases h : i.val < 139231
            case pos =>
              have hir : i = (139230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139230
            case neg =>
              by_cases h : i.val < 139232
              case pos =>
                have hir : i = (139231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139231
              case neg =>
                have hir : i = (139232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139232
        case neg =>
          by_cases h : i.val < 139236
          case pos =>
            by_cases h : i.val < 139234
            case pos =>
              have hir : i = (139233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139233
            case neg =>
              by_cases h : i.val < 139235
              case pos =>
                have hir : i = (139234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139234
              case neg =>
                have hir : i = (139235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139235
          case neg =>
            by_cases h : i.val < 139238
            case pos =>
              by_cases h : i.val < 139237
              case pos =>
                have hir : i = (139236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139236
              case neg =>
                have hir : i = (139237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139237
            case neg =>
              by_cases h : i.val < 139239
              case pos =>
                have hir : i = (139238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139238
              case neg =>
                have hir : i = (139239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I055

/-- The complete scalar relation interval [139240,139340). -/
theorem I056 (i : Fin 149155) (hlo : 139240 ≤ i.val) (hhi : i.val < 139340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 139290
  case pos =>
    by_cases h : i.val < 139265
    case pos =>
      by_cases h : i.val < 139252
      case pos =>
        by_cases h : i.val < 139246
        case pos =>
          by_cases h : i.val < 139243
          case pos =>
            by_cases h : i.val < 139241
            case pos =>
              have hir : i = (139240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139240
            case neg =>
              by_cases h : i.val < 139242
              case pos =>
                have hir : i = (139241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139241
              case neg =>
                have hir : i = (139242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139242
          case neg =>
            by_cases h : i.val < 139244
            case pos =>
              have hir : i = (139243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139243
            case neg =>
              by_cases h : i.val < 139245
              case pos =>
                have hir : i = (139244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139244
              case neg =>
                have hir : i = (139245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139245
        case neg =>
          by_cases h : i.val < 139249
          case pos =>
            by_cases h : i.val < 139247
            case pos =>
              have hir : i = (139246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139246
            case neg =>
              by_cases h : i.val < 139248
              case pos =>
                have hir : i = (139247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139247
              case neg =>
                have hir : i = (139248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139248
          case neg =>
            by_cases h : i.val < 139250
            case pos =>
              have hir : i = (139249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139249
            case neg =>
              by_cases h : i.val < 139251
              case pos =>
                have hir : i = (139250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139250
              case neg =>
                have hir : i = (139251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139251
      case neg =>
        by_cases h : i.val < 139258
        case pos =>
          by_cases h : i.val < 139255
          case pos =>
            by_cases h : i.val < 139253
            case pos =>
              have hir : i = (139252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139252
            case neg =>
              by_cases h : i.val < 139254
              case pos =>
                have hir : i = (139253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139253
              case neg =>
                have hir : i = (139254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139254
          case neg =>
            by_cases h : i.val < 139256
            case pos =>
              have hir : i = (139255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139255
            case neg =>
              by_cases h : i.val < 139257
              case pos =>
                have hir : i = (139256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139256
              case neg =>
                have hir : i = (139257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139257
        case neg =>
          by_cases h : i.val < 139261
          case pos =>
            by_cases h : i.val < 139259
            case pos =>
              have hir : i = (139258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139258
            case neg =>
              by_cases h : i.val < 139260
              case pos =>
                have hir : i = (139259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139259
              case neg =>
                have hir : i = (139260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139260
          case neg =>
            by_cases h : i.val < 139263
            case pos =>
              by_cases h : i.val < 139262
              case pos =>
                have hir : i = (139261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139261
              case neg =>
                have hir : i = (139262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139262
            case neg =>
              by_cases h : i.val < 139264
              case pos =>
                have hir : i = (139263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139263
              case neg =>
                have hir : i = (139264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139264
    case neg =>
      by_cases h : i.val < 139277
      case pos =>
        by_cases h : i.val < 139271
        case pos =>
          by_cases h : i.val < 139268
          case pos =>
            by_cases h : i.val < 139266
            case pos =>
              have hir : i = (139265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139265
            case neg =>
              by_cases h : i.val < 139267
              case pos =>
                have hir : i = (139266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139266
              case neg =>
                have hir : i = (139267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139267
          case neg =>
            by_cases h : i.val < 139269
            case pos =>
              have hir : i = (139268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139268
            case neg =>
              by_cases h : i.val < 139270
              case pos =>
                have hir : i = (139269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139269
              case neg =>
                have hir : i = (139270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139270
        case neg =>
          by_cases h : i.val < 139274
          case pos =>
            by_cases h : i.val < 139272
            case pos =>
              have hir : i = (139271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139271
            case neg =>
              by_cases h : i.val < 139273
              case pos =>
                have hir : i = (139272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139272
              case neg =>
                have hir : i = (139273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139273
          case neg =>
            by_cases h : i.val < 139275
            case pos =>
              have hir : i = (139274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139274
            case neg =>
              by_cases h : i.val < 139276
              case pos =>
                have hir : i = (139275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139275
              case neg =>
                have hir : i = (139276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139276
      case neg =>
        by_cases h : i.val < 139283
        case pos =>
          by_cases h : i.val < 139280
          case pos =>
            by_cases h : i.val < 139278
            case pos =>
              have hir : i = (139277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139277
            case neg =>
              by_cases h : i.val < 139279
              case pos =>
                have hir : i = (139278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139278
              case neg =>
                have hir : i = (139279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139279
          case neg =>
            by_cases h : i.val < 139281
            case pos =>
              have hir : i = (139280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139280
            case neg =>
              by_cases h : i.val < 139282
              case pos =>
                have hir : i = (139281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139281
              case neg =>
                have hir : i = (139282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139282
        case neg =>
          by_cases h : i.val < 139286
          case pos =>
            by_cases h : i.val < 139284
            case pos =>
              have hir : i = (139283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139283
            case neg =>
              by_cases h : i.val < 139285
              case pos =>
                have hir : i = (139284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139284
              case neg =>
                have hir : i = (139285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139285
          case neg =>
            by_cases h : i.val < 139288
            case pos =>
              by_cases h : i.val < 139287
              case pos =>
                have hir : i = (139286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139286
              case neg =>
                have hir : i = (139287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139287
            case neg =>
              by_cases h : i.val < 139289
              case pos =>
                have hir : i = (139288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139288
              case neg =>
                have hir : i = (139289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139289
  case neg =>
    by_cases h : i.val < 139315
    case pos =>
      by_cases h : i.val < 139302
      case pos =>
        by_cases h : i.val < 139296
        case pos =>
          by_cases h : i.val < 139293
          case pos =>
            by_cases h : i.val < 139291
            case pos =>
              have hir : i = (139290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139290
            case neg =>
              by_cases h : i.val < 139292
              case pos =>
                have hir : i = (139291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139291
              case neg =>
                have hir : i = (139292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139292
          case neg =>
            by_cases h : i.val < 139294
            case pos =>
              have hir : i = (139293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139293
            case neg =>
              by_cases h : i.val < 139295
              case pos =>
                have hir : i = (139294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139294
              case neg =>
                have hir : i = (139295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139295
        case neg =>
          by_cases h : i.val < 139299
          case pos =>
            by_cases h : i.val < 139297
            case pos =>
              have hir : i = (139296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139296
            case neg =>
              by_cases h : i.val < 139298
              case pos =>
                have hir : i = (139297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139297
              case neg =>
                have hir : i = (139298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139298
          case neg =>
            by_cases h : i.val < 139300
            case pos =>
              have hir : i = (139299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139299
            case neg =>
              by_cases h : i.val < 139301
              case pos =>
                have hir : i = (139300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139300
              case neg =>
                have hir : i = (139301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139301
      case neg =>
        by_cases h : i.val < 139308
        case pos =>
          by_cases h : i.val < 139305
          case pos =>
            by_cases h : i.val < 139303
            case pos =>
              have hir : i = (139302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139302
            case neg =>
              by_cases h : i.val < 139304
              case pos =>
                have hir : i = (139303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139303
              case neg =>
                have hir : i = (139304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139304
          case neg =>
            by_cases h : i.val < 139306
            case pos =>
              have hir : i = (139305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139305
            case neg =>
              by_cases h : i.val < 139307
              case pos =>
                have hir : i = (139306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139306
              case neg =>
                have hir : i = (139307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139307
        case neg =>
          by_cases h : i.val < 139311
          case pos =>
            by_cases h : i.val < 139309
            case pos =>
              have hir : i = (139308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139308
            case neg =>
              by_cases h : i.val < 139310
              case pos =>
                have hir : i = (139309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139309
              case neg =>
                have hir : i = (139310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139310
          case neg =>
            by_cases h : i.val < 139313
            case pos =>
              by_cases h : i.val < 139312
              case pos =>
                have hir : i = (139311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139311
              case neg =>
                have hir : i = (139312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139312
            case neg =>
              by_cases h : i.val < 139314
              case pos =>
                have hir : i = (139313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139313
              case neg =>
                have hir : i = (139314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139314
    case neg =>
      by_cases h : i.val < 139327
      case pos =>
        by_cases h : i.val < 139321
        case pos =>
          by_cases h : i.val < 139318
          case pos =>
            by_cases h : i.val < 139316
            case pos =>
              have hir : i = (139315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139315
            case neg =>
              by_cases h : i.val < 139317
              case pos =>
                have hir : i = (139316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139316
              case neg =>
                have hir : i = (139317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139317
          case neg =>
            by_cases h : i.val < 139319
            case pos =>
              have hir : i = (139318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139318
            case neg =>
              by_cases h : i.val < 139320
              case pos =>
                have hir : i = (139319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139319
              case neg =>
                have hir : i = (139320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139320
        case neg =>
          by_cases h : i.val < 139324
          case pos =>
            by_cases h : i.val < 139322
            case pos =>
              have hir : i = (139321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139321
            case neg =>
              by_cases h : i.val < 139323
              case pos =>
                have hir : i = (139322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139322
              case neg =>
                have hir : i = (139323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139323
          case neg =>
            by_cases h : i.val < 139325
            case pos =>
              have hir : i = (139324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139324
            case neg =>
              by_cases h : i.val < 139326
              case pos =>
                have hir : i = (139325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139325
              case neg =>
                have hir : i = (139326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139326
      case neg =>
        by_cases h : i.val < 139333
        case pos =>
          by_cases h : i.val < 139330
          case pos =>
            by_cases h : i.val < 139328
            case pos =>
              have hir : i = (139327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139327
            case neg =>
              by_cases h : i.val < 139329
              case pos =>
                have hir : i = (139328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139328
              case neg =>
                have hir : i = (139329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139329
          case neg =>
            by_cases h : i.val < 139331
            case pos =>
              have hir : i = (139330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139330
            case neg =>
              by_cases h : i.val < 139332
              case pos =>
                have hir : i = (139331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139331
              case neg =>
                have hir : i = (139332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139332
        case neg =>
          by_cases h : i.val < 139336
          case pos =>
            by_cases h : i.val < 139334
            case pos =>
              have hir : i = (139333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139333
            case neg =>
              by_cases h : i.val < 139335
              case pos =>
                have hir : i = (139334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139334
              case neg =>
                have hir : i = (139335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139335
          case neg =>
            by_cases h : i.val < 139338
            case pos =>
              by_cases h : i.val < 139337
              case pos =>
                have hir : i = (139336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139336
              case neg =>
                have hir : i = (139337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139337
            case neg =>
              by_cases h : i.val < 139339
              case pos =>
                have hir : i = (139338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139338
              case neg =>
                have hir : i = (139339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I056

/-- The complete scalar relation interval [139340,139440). -/
theorem I057 (i : Fin 149155) (hlo : 139340 ≤ i.val) (hhi : i.val < 139440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 139390
  case pos =>
    by_cases h : i.val < 139365
    case pos =>
      by_cases h : i.val < 139352
      case pos =>
        by_cases h : i.val < 139346
        case pos =>
          by_cases h : i.val < 139343
          case pos =>
            by_cases h : i.val < 139341
            case pos =>
              have hir : i = (139340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139340
            case neg =>
              by_cases h : i.val < 139342
              case pos =>
                have hir : i = (139341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139341
              case neg =>
                have hir : i = (139342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139342
          case neg =>
            by_cases h : i.val < 139344
            case pos =>
              have hir : i = (139343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139343
            case neg =>
              by_cases h : i.val < 139345
              case pos =>
                have hir : i = (139344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139344
              case neg =>
                have hir : i = (139345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139345
        case neg =>
          by_cases h : i.val < 139349
          case pos =>
            by_cases h : i.val < 139347
            case pos =>
              have hir : i = (139346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139346
            case neg =>
              by_cases h : i.val < 139348
              case pos =>
                have hir : i = (139347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139347
              case neg =>
                have hir : i = (139348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139348
          case neg =>
            by_cases h : i.val < 139350
            case pos =>
              have hir : i = (139349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139349
            case neg =>
              by_cases h : i.val < 139351
              case pos =>
                have hir : i = (139350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139350
              case neg =>
                have hir : i = (139351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139351
      case neg =>
        by_cases h : i.val < 139358
        case pos =>
          by_cases h : i.val < 139355
          case pos =>
            by_cases h : i.val < 139353
            case pos =>
              have hir : i = (139352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139352
            case neg =>
              by_cases h : i.val < 139354
              case pos =>
                have hir : i = (139353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139353
              case neg =>
                have hir : i = (139354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139354
          case neg =>
            by_cases h : i.val < 139356
            case pos =>
              have hir : i = (139355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139355
            case neg =>
              by_cases h : i.val < 139357
              case pos =>
                have hir : i = (139356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139356
              case neg =>
                have hir : i = (139357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139357
        case neg =>
          by_cases h : i.val < 139361
          case pos =>
            by_cases h : i.val < 139359
            case pos =>
              have hir : i = (139358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139358
            case neg =>
              by_cases h : i.val < 139360
              case pos =>
                have hir : i = (139359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139359
              case neg =>
                have hir : i = (139360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139360
          case neg =>
            by_cases h : i.val < 139363
            case pos =>
              by_cases h : i.val < 139362
              case pos =>
                have hir : i = (139361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139361
              case neg =>
                have hir : i = (139362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139362
            case neg =>
              by_cases h : i.val < 139364
              case pos =>
                have hir : i = (139363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139363
              case neg =>
                have hir : i = (139364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139364
    case neg =>
      by_cases h : i.val < 139377
      case pos =>
        by_cases h : i.val < 139371
        case pos =>
          by_cases h : i.val < 139368
          case pos =>
            by_cases h : i.val < 139366
            case pos =>
              have hir : i = (139365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139365
            case neg =>
              by_cases h : i.val < 139367
              case pos =>
                have hir : i = (139366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139366
              case neg =>
                have hir : i = (139367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139367
          case neg =>
            by_cases h : i.val < 139369
            case pos =>
              have hir : i = (139368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139368
            case neg =>
              by_cases h : i.val < 139370
              case pos =>
                have hir : i = (139369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139369
              case neg =>
                have hir : i = (139370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139370
        case neg =>
          by_cases h : i.val < 139374
          case pos =>
            by_cases h : i.val < 139372
            case pos =>
              have hir : i = (139371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139371
            case neg =>
              by_cases h : i.val < 139373
              case pos =>
                have hir : i = (139372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139372
              case neg =>
                have hir : i = (139373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139373
          case neg =>
            by_cases h : i.val < 139375
            case pos =>
              have hir : i = (139374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139374
            case neg =>
              by_cases h : i.val < 139376
              case pos =>
                have hir : i = (139375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139375
              case neg =>
                have hir : i = (139376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139376
      case neg =>
        by_cases h : i.val < 139383
        case pos =>
          by_cases h : i.val < 139380
          case pos =>
            by_cases h : i.val < 139378
            case pos =>
              have hir : i = (139377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139377
            case neg =>
              by_cases h : i.val < 139379
              case pos =>
                have hir : i = (139378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139378
              case neg =>
                have hir : i = (139379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139379
          case neg =>
            by_cases h : i.val < 139381
            case pos =>
              have hir : i = (139380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139380
            case neg =>
              by_cases h : i.val < 139382
              case pos =>
                have hir : i = (139381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139381
              case neg =>
                have hir : i = (139382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139382
        case neg =>
          by_cases h : i.val < 139386
          case pos =>
            by_cases h : i.val < 139384
            case pos =>
              have hir : i = (139383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139383
            case neg =>
              by_cases h : i.val < 139385
              case pos =>
                have hir : i = (139384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139384
              case neg =>
                have hir : i = (139385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139385
          case neg =>
            by_cases h : i.val < 139388
            case pos =>
              by_cases h : i.val < 139387
              case pos =>
                have hir : i = (139386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139386
              case neg =>
                have hir : i = (139387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139387
            case neg =>
              by_cases h : i.val < 139389
              case pos =>
                have hir : i = (139388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139388
              case neg =>
                have hir : i = (139389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139389
  case neg =>
    by_cases h : i.val < 139415
    case pos =>
      by_cases h : i.val < 139402
      case pos =>
        by_cases h : i.val < 139396
        case pos =>
          by_cases h : i.val < 139393
          case pos =>
            by_cases h : i.val < 139391
            case pos =>
              have hir : i = (139390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139390
            case neg =>
              by_cases h : i.val < 139392
              case pos =>
                have hir : i = (139391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139391
              case neg =>
                have hir : i = (139392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139392
          case neg =>
            by_cases h : i.val < 139394
            case pos =>
              have hir : i = (139393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139393
            case neg =>
              by_cases h : i.val < 139395
              case pos =>
                have hir : i = (139394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139394
              case neg =>
                have hir : i = (139395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139395
        case neg =>
          by_cases h : i.val < 139399
          case pos =>
            by_cases h : i.val < 139397
            case pos =>
              have hir : i = (139396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139396
            case neg =>
              by_cases h : i.val < 139398
              case pos =>
                have hir : i = (139397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139397
              case neg =>
                have hir : i = (139398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139398
          case neg =>
            by_cases h : i.val < 139400
            case pos =>
              have hir : i = (139399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139399
            case neg =>
              by_cases h : i.val < 139401
              case pos =>
                have hir : i = (139400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139400
              case neg =>
                have hir : i = (139401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139401
      case neg =>
        by_cases h : i.val < 139408
        case pos =>
          by_cases h : i.val < 139405
          case pos =>
            by_cases h : i.val < 139403
            case pos =>
              have hir : i = (139402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139402
            case neg =>
              by_cases h : i.val < 139404
              case pos =>
                have hir : i = (139403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139403
              case neg =>
                have hir : i = (139404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139404
          case neg =>
            by_cases h : i.val < 139406
            case pos =>
              have hir : i = (139405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139405
            case neg =>
              by_cases h : i.val < 139407
              case pos =>
                have hir : i = (139406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139406
              case neg =>
                have hir : i = (139407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139407
        case neg =>
          by_cases h : i.val < 139411
          case pos =>
            by_cases h : i.val < 139409
            case pos =>
              have hir : i = (139408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139408
            case neg =>
              by_cases h : i.val < 139410
              case pos =>
                have hir : i = (139409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139409
              case neg =>
                have hir : i = (139410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139410
          case neg =>
            by_cases h : i.val < 139413
            case pos =>
              by_cases h : i.val < 139412
              case pos =>
                have hir : i = (139411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139411
              case neg =>
                have hir : i = (139412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139412
            case neg =>
              by_cases h : i.val < 139414
              case pos =>
                have hir : i = (139413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139413
              case neg =>
                have hir : i = (139414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139414
    case neg =>
      by_cases h : i.val < 139427
      case pos =>
        by_cases h : i.val < 139421
        case pos =>
          by_cases h : i.val < 139418
          case pos =>
            by_cases h : i.val < 139416
            case pos =>
              have hir : i = (139415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139415
            case neg =>
              by_cases h : i.val < 139417
              case pos =>
                have hir : i = (139416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139416
              case neg =>
                have hir : i = (139417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139417
          case neg =>
            by_cases h : i.val < 139419
            case pos =>
              have hir : i = (139418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139418
            case neg =>
              by_cases h : i.val < 139420
              case pos =>
                have hir : i = (139419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139419
              case neg =>
                have hir : i = (139420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139420
        case neg =>
          by_cases h : i.val < 139424
          case pos =>
            by_cases h : i.val < 139422
            case pos =>
              have hir : i = (139421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139421
            case neg =>
              by_cases h : i.val < 139423
              case pos =>
                have hir : i = (139422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139422
              case neg =>
                have hir : i = (139423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139423
          case neg =>
            by_cases h : i.val < 139425
            case pos =>
              have hir : i = (139424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139424
            case neg =>
              by_cases h : i.val < 139426
              case pos =>
                have hir : i = (139425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139425
              case neg =>
                have hir : i = (139426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139426
      case neg =>
        by_cases h : i.val < 139433
        case pos =>
          by_cases h : i.val < 139430
          case pos =>
            by_cases h : i.val < 139428
            case pos =>
              have hir : i = (139427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139427
            case neg =>
              by_cases h : i.val < 139429
              case pos =>
                have hir : i = (139428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139428
              case neg =>
                have hir : i = (139429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139429
          case neg =>
            by_cases h : i.val < 139431
            case pos =>
              have hir : i = (139430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139430
            case neg =>
              by_cases h : i.val < 139432
              case pos =>
                have hir : i = (139431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139431
              case neg =>
                have hir : i = (139432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139432
        case neg =>
          by_cases h : i.val < 139436
          case pos =>
            by_cases h : i.val < 139434
            case pos =>
              have hir : i = (139433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139433
            case neg =>
              by_cases h : i.val < 139435
              case pos =>
                have hir : i = (139434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139434
              case neg =>
                have hir : i = (139435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139435
          case neg =>
            by_cases h : i.val < 139438
            case pos =>
              by_cases h : i.val < 139437
              case pos =>
                have hir : i = (139436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139436
              case neg =>
                have hir : i = (139437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139437
            case neg =>
              by_cases h : i.val < 139439
              case pos =>
                have hir : i = (139438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139438
              case neg =>
                have hir : i = (139439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I057

/-- The complete scalar relation interval [139440,139540). -/
theorem I058 (i : Fin 149155) (hlo : 139440 ≤ i.val) (hhi : i.val < 139540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 139490
  case pos =>
    by_cases h : i.val < 139465
    case pos =>
      by_cases h : i.val < 139452
      case pos =>
        by_cases h : i.val < 139446
        case pos =>
          by_cases h : i.val < 139443
          case pos =>
            by_cases h : i.val < 139441
            case pos =>
              have hir : i = (139440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139440
            case neg =>
              by_cases h : i.val < 139442
              case pos =>
                have hir : i = (139441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139441
              case neg =>
                have hir : i = (139442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139442
          case neg =>
            by_cases h : i.val < 139444
            case pos =>
              have hir : i = (139443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139443
            case neg =>
              by_cases h : i.val < 139445
              case pos =>
                have hir : i = (139444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139444
              case neg =>
                have hir : i = (139445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139445
        case neg =>
          by_cases h : i.val < 139449
          case pos =>
            by_cases h : i.val < 139447
            case pos =>
              have hir : i = (139446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139446
            case neg =>
              by_cases h : i.val < 139448
              case pos =>
                have hir : i = (139447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139447
              case neg =>
                have hir : i = (139448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139448
          case neg =>
            by_cases h : i.val < 139450
            case pos =>
              have hir : i = (139449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139449
            case neg =>
              by_cases h : i.val < 139451
              case pos =>
                have hir : i = (139450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139450
              case neg =>
                have hir : i = (139451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139451
      case neg =>
        by_cases h : i.val < 139458
        case pos =>
          by_cases h : i.val < 139455
          case pos =>
            by_cases h : i.val < 139453
            case pos =>
              have hir : i = (139452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139452
            case neg =>
              by_cases h : i.val < 139454
              case pos =>
                have hir : i = (139453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139453
              case neg =>
                have hir : i = (139454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139454
          case neg =>
            by_cases h : i.val < 139456
            case pos =>
              have hir : i = (139455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139455
            case neg =>
              by_cases h : i.val < 139457
              case pos =>
                have hir : i = (139456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139456
              case neg =>
                have hir : i = (139457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139457
        case neg =>
          by_cases h : i.val < 139461
          case pos =>
            by_cases h : i.val < 139459
            case pos =>
              have hir : i = (139458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139458
            case neg =>
              by_cases h : i.val < 139460
              case pos =>
                have hir : i = (139459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139459
              case neg =>
                have hir : i = (139460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139460
          case neg =>
            by_cases h : i.val < 139463
            case pos =>
              by_cases h : i.val < 139462
              case pos =>
                have hir : i = (139461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139461
              case neg =>
                have hir : i = (139462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139462
            case neg =>
              by_cases h : i.val < 139464
              case pos =>
                have hir : i = (139463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139463
              case neg =>
                have hir : i = (139464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139464
    case neg =>
      by_cases h : i.val < 139477
      case pos =>
        by_cases h : i.val < 139471
        case pos =>
          by_cases h : i.val < 139468
          case pos =>
            by_cases h : i.val < 139466
            case pos =>
              have hir : i = (139465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139465
            case neg =>
              by_cases h : i.val < 139467
              case pos =>
                have hir : i = (139466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139466
              case neg =>
                have hir : i = (139467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139467
          case neg =>
            by_cases h : i.val < 139469
            case pos =>
              have hir : i = (139468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139468
            case neg =>
              by_cases h : i.val < 139470
              case pos =>
                have hir : i = (139469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139469
              case neg =>
                have hir : i = (139470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139470
        case neg =>
          by_cases h : i.val < 139474
          case pos =>
            by_cases h : i.val < 139472
            case pos =>
              have hir : i = (139471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139471
            case neg =>
              by_cases h : i.val < 139473
              case pos =>
                have hir : i = (139472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139472
              case neg =>
                have hir : i = (139473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139473
          case neg =>
            by_cases h : i.val < 139475
            case pos =>
              have hir : i = (139474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139474
            case neg =>
              by_cases h : i.val < 139476
              case pos =>
                have hir : i = (139475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139475
              case neg =>
                have hir : i = (139476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139476
      case neg =>
        by_cases h : i.val < 139483
        case pos =>
          by_cases h : i.val < 139480
          case pos =>
            by_cases h : i.val < 139478
            case pos =>
              have hir : i = (139477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139477
            case neg =>
              by_cases h : i.val < 139479
              case pos =>
                have hir : i = (139478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139478
              case neg =>
                have hir : i = (139479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139479
          case neg =>
            by_cases h : i.val < 139481
            case pos =>
              have hir : i = (139480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139480
            case neg =>
              by_cases h : i.val < 139482
              case pos =>
                have hir : i = (139481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139481
              case neg =>
                have hir : i = (139482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139482
        case neg =>
          by_cases h : i.val < 139486
          case pos =>
            by_cases h : i.val < 139484
            case pos =>
              have hir : i = (139483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139483
            case neg =>
              by_cases h : i.val < 139485
              case pos =>
                have hir : i = (139484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139484
              case neg =>
                have hir : i = (139485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139485
          case neg =>
            by_cases h : i.val < 139488
            case pos =>
              by_cases h : i.val < 139487
              case pos =>
                have hir : i = (139486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139486
              case neg =>
                have hir : i = (139487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139487
            case neg =>
              by_cases h : i.val < 139489
              case pos =>
                have hir : i = (139488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139488
              case neg =>
                have hir : i = (139489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139489
  case neg =>
    by_cases h : i.val < 139515
    case pos =>
      by_cases h : i.val < 139502
      case pos =>
        by_cases h : i.val < 139496
        case pos =>
          by_cases h : i.val < 139493
          case pos =>
            by_cases h : i.val < 139491
            case pos =>
              have hir : i = (139490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139490
            case neg =>
              by_cases h : i.val < 139492
              case pos =>
                have hir : i = (139491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139491
              case neg =>
                have hir : i = (139492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139492
          case neg =>
            by_cases h : i.val < 139494
            case pos =>
              have hir : i = (139493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139493
            case neg =>
              by_cases h : i.val < 139495
              case pos =>
                have hir : i = (139494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139494
              case neg =>
                have hir : i = (139495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139495
        case neg =>
          by_cases h : i.val < 139499
          case pos =>
            by_cases h : i.val < 139497
            case pos =>
              have hir : i = (139496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139496
            case neg =>
              by_cases h : i.val < 139498
              case pos =>
                have hir : i = (139497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139497
              case neg =>
                have hir : i = (139498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139498
          case neg =>
            by_cases h : i.val < 139500
            case pos =>
              have hir : i = (139499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139499
            case neg =>
              by_cases h : i.val < 139501
              case pos =>
                have hir : i = (139500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139500
              case neg =>
                have hir : i = (139501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139501
      case neg =>
        by_cases h : i.val < 139508
        case pos =>
          by_cases h : i.val < 139505
          case pos =>
            by_cases h : i.val < 139503
            case pos =>
              have hir : i = (139502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139502
            case neg =>
              by_cases h : i.val < 139504
              case pos =>
                have hir : i = (139503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139503
              case neg =>
                have hir : i = (139504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139504
          case neg =>
            by_cases h : i.val < 139506
            case pos =>
              have hir : i = (139505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139505
            case neg =>
              by_cases h : i.val < 139507
              case pos =>
                have hir : i = (139506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139506
              case neg =>
                have hir : i = (139507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139507
        case neg =>
          by_cases h : i.val < 139511
          case pos =>
            by_cases h : i.val < 139509
            case pos =>
              have hir : i = (139508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139508
            case neg =>
              by_cases h : i.val < 139510
              case pos =>
                have hir : i = (139509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139509
              case neg =>
                have hir : i = (139510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139510
          case neg =>
            by_cases h : i.val < 139513
            case pos =>
              by_cases h : i.val < 139512
              case pos =>
                have hir : i = (139511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139511
              case neg =>
                have hir : i = (139512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139512
            case neg =>
              by_cases h : i.val < 139514
              case pos =>
                have hir : i = (139513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139513
              case neg =>
                have hir : i = (139514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139514
    case neg =>
      by_cases h : i.val < 139527
      case pos =>
        by_cases h : i.val < 139521
        case pos =>
          by_cases h : i.val < 139518
          case pos =>
            by_cases h : i.val < 139516
            case pos =>
              have hir : i = (139515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139515
            case neg =>
              by_cases h : i.val < 139517
              case pos =>
                have hir : i = (139516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139516
              case neg =>
                have hir : i = (139517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139517
          case neg =>
            by_cases h : i.val < 139519
            case pos =>
              have hir : i = (139518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139518
            case neg =>
              by_cases h : i.val < 139520
              case pos =>
                have hir : i = (139519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139519
              case neg =>
                have hir : i = (139520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139520
        case neg =>
          by_cases h : i.val < 139524
          case pos =>
            by_cases h : i.val < 139522
            case pos =>
              have hir : i = (139521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139521
            case neg =>
              by_cases h : i.val < 139523
              case pos =>
                have hir : i = (139522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139522
              case neg =>
                have hir : i = (139523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139523
          case neg =>
            by_cases h : i.val < 139525
            case pos =>
              have hir : i = (139524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139524
            case neg =>
              by_cases h : i.val < 139526
              case pos =>
                have hir : i = (139525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139525
              case neg =>
                have hir : i = (139526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139526
      case neg =>
        by_cases h : i.val < 139533
        case pos =>
          by_cases h : i.val < 139530
          case pos =>
            by_cases h : i.val < 139528
            case pos =>
              have hir : i = (139527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139527
            case neg =>
              by_cases h : i.val < 139529
              case pos =>
                have hir : i = (139528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139528
              case neg =>
                have hir : i = (139529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139529
          case neg =>
            by_cases h : i.val < 139531
            case pos =>
              have hir : i = (139530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139530
            case neg =>
              by_cases h : i.val < 139532
              case pos =>
                have hir : i = (139531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139531
              case neg =>
                have hir : i = (139532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139532
        case neg =>
          by_cases h : i.val < 139536
          case pos =>
            by_cases h : i.val < 139534
            case pos =>
              have hir : i = (139533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139533
            case neg =>
              by_cases h : i.val < 139535
              case pos =>
                have hir : i = (139534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139534
              case neg =>
                have hir : i = (139535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139535
          case neg =>
            by_cases h : i.val < 139538
            case pos =>
              by_cases h : i.val < 139537
              case pos =>
                have hir : i = (139536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139536
              case neg =>
                have hir : i = (139537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139537
            case neg =>
              by_cases h : i.val < 139539
              case pos =>
                have hir : i = (139538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139538
              case neg =>
                have hir : i = (139539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I058

/-- The complete scalar relation interval [139540,139640). -/
theorem I059 (i : Fin 149155) (hlo : 139540 ≤ i.val) (hhi : i.val < 139640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 139590
  case pos =>
    by_cases h : i.val < 139565
    case pos =>
      by_cases h : i.val < 139552
      case pos =>
        by_cases h : i.val < 139546
        case pos =>
          by_cases h : i.val < 139543
          case pos =>
            by_cases h : i.val < 139541
            case pos =>
              have hir : i = (139540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139540
            case neg =>
              by_cases h : i.val < 139542
              case pos =>
                have hir : i = (139541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139541
              case neg =>
                have hir : i = (139542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139542
          case neg =>
            by_cases h : i.val < 139544
            case pos =>
              have hir : i = (139543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139543
            case neg =>
              by_cases h : i.val < 139545
              case pos =>
                have hir : i = (139544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139544
              case neg =>
                have hir : i = (139545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139545
        case neg =>
          by_cases h : i.val < 139549
          case pos =>
            by_cases h : i.val < 139547
            case pos =>
              have hir : i = (139546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139546
            case neg =>
              by_cases h : i.val < 139548
              case pos =>
                have hir : i = (139547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139547
              case neg =>
                have hir : i = (139548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139548
          case neg =>
            by_cases h : i.val < 139550
            case pos =>
              have hir : i = (139549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139549
            case neg =>
              by_cases h : i.val < 139551
              case pos =>
                have hir : i = (139550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139550
              case neg =>
                have hir : i = (139551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139551
      case neg =>
        by_cases h : i.val < 139558
        case pos =>
          by_cases h : i.val < 139555
          case pos =>
            by_cases h : i.val < 139553
            case pos =>
              have hir : i = (139552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139552
            case neg =>
              by_cases h : i.val < 139554
              case pos =>
                have hir : i = (139553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139553
              case neg =>
                have hir : i = (139554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139554
          case neg =>
            by_cases h : i.val < 139556
            case pos =>
              have hir : i = (139555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139555
            case neg =>
              by_cases h : i.val < 139557
              case pos =>
                have hir : i = (139556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139556
              case neg =>
                have hir : i = (139557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139557
        case neg =>
          by_cases h : i.val < 139561
          case pos =>
            by_cases h : i.val < 139559
            case pos =>
              have hir : i = (139558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139558
            case neg =>
              by_cases h : i.val < 139560
              case pos =>
                have hir : i = (139559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139559
              case neg =>
                have hir : i = (139560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139560
          case neg =>
            by_cases h : i.val < 139563
            case pos =>
              by_cases h : i.val < 139562
              case pos =>
                have hir : i = (139561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139561
              case neg =>
                have hir : i = (139562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139562
            case neg =>
              by_cases h : i.val < 139564
              case pos =>
                have hir : i = (139563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139563
              case neg =>
                have hir : i = (139564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139564
    case neg =>
      by_cases h : i.val < 139577
      case pos =>
        by_cases h : i.val < 139571
        case pos =>
          by_cases h : i.val < 139568
          case pos =>
            by_cases h : i.val < 139566
            case pos =>
              have hir : i = (139565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139565
            case neg =>
              by_cases h : i.val < 139567
              case pos =>
                have hir : i = (139566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139566
              case neg =>
                have hir : i = (139567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139567
          case neg =>
            by_cases h : i.val < 139569
            case pos =>
              have hir : i = (139568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139568
            case neg =>
              by_cases h : i.val < 139570
              case pos =>
                have hir : i = (139569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139569
              case neg =>
                have hir : i = (139570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139570
        case neg =>
          by_cases h : i.val < 139574
          case pos =>
            by_cases h : i.val < 139572
            case pos =>
              have hir : i = (139571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139571
            case neg =>
              by_cases h : i.val < 139573
              case pos =>
                have hir : i = (139572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139572
              case neg =>
                have hir : i = (139573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139573
          case neg =>
            by_cases h : i.val < 139575
            case pos =>
              have hir : i = (139574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139574
            case neg =>
              by_cases h : i.val < 139576
              case pos =>
                have hir : i = (139575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139575
              case neg =>
                have hir : i = (139576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139576
      case neg =>
        by_cases h : i.val < 139583
        case pos =>
          by_cases h : i.val < 139580
          case pos =>
            by_cases h : i.val < 139578
            case pos =>
              have hir : i = (139577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139577
            case neg =>
              by_cases h : i.val < 139579
              case pos =>
                have hir : i = (139578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139578
              case neg =>
                have hir : i = (139579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139579
          case neg =>
            by_cases h : i.val < 139581
            case pos =>
              have hir : i = (139580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139580
            case neg =>
              by_cases h : i.val < 139582
              case pos =>
                have hir : i = (139581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139581
              case neg =>
                have hir : i = (139582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139582
        case neg =>
          by_cases h : i.val < 139586
          case pos =>
            by_cases h : i.val < 139584
            case pos =>
              have hir : i = (139583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139583
            case neg =>
              by_cases h : i.val < 139585
              case pos =>
                have hir : i = (139584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139584
              case neg =>
                have hir : i = (139585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139585
          case neg =>
            by_cases h : i.val < 139588
            case pos =>
              by_cases h : i.val < 139587
              case pos =>
                have hir : i = (139586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139586
              case neg =>
                have hir : i = (139587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139587
            case neg =>
              by_cases h : i.val < 139589
              case pos =>
                have hir : i = (139588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139588
              case neg =>
                have hir : i = (139589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139589
  case neg =>
    by_cases h : i.val < 139615
    case pos =>
      by_cases h : i.val < 139602
      case pos =>
        by_cases h : i.val < 139596
        case pos =>
          by_cases h : i.val < 139593
          case pos =>
            by_cases h : i.val < 139591
            case pos =>
              have hir : i = (139590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139590
            case neg =>
              by_cases h : i.val < 139592
              case pos =>
                have hir : i = (139591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139591
              case neg =>
                have hir : i = (139592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139592
          case neg =>
            by_cases h : i.val < 139594
            case pos =>
              have hir : i = (139593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139593
            case neg =>
              by_cases h : i.val < 139595
              case pos =>
                have hir : i = (139594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139594
              case neg =>
                have hir : i = (139595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139595
        case neg =>
          by_cases h : i.val < 139599
          case pos =>
            by_cases h : i.val < 139597
            case pos =>
              have hir : i = (139596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139596
            case neg =>
              by_cases h : i.val < 139598
              case pos =>
                have hir : i = (139597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139597
              case neg =>
                have hir : i = (139598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139598
          case neg =>
            by_cases h : i.val < 139600
            case pos =>
              have hir : i = (139599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139599
            case neg =>
              by_cases h : i.val < 139601
              case pos =>
                have hir : i = (139600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139600
              case neg =>
                have hir : i = (139601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139601
      case neg =>
        by_cases h : i.val < 139608
        case pos =>
          by_cases h : i.val < 139605
          case pos =>
            by_cases h : i.val < 139603
            case pos =>
              have hir : i = (139602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139602
            case neg =>
              by_cases h : i.val < 139604
              case pos =>
                have hir : i = (139603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139603
              case neg =>
                have hir : i = (139604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139604
          case neg =>
            by_cases h : i.val < 139606
            case pos =>
              have hir : i = (139605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139605
            case neg =>
              by_cases h : i.val < 139607
              case pos =>
                have hir : i = (139606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139606
              case neg =>
                have hir : i = (139607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139607
        case neg =>
          by_cases h : i.val < 139611
          case pos =>
            by_cases h : i.val < 139609
            case pos =>
              have hir : i = (139608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139608
            case neg =>
              by_cases h : i.val < 139610
              case pos =>
                have hir : i = (139609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139609
              case neg =>
                have hir : i = (139610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139610
          case neg =>
            by_cases h : i.val < 139613
            case pos =>
              by_cases h : i.val < 139612
              case pos =>
                have hir : i = (139611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139611
              case neg =>
                have hir : i = (139612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139612
            case neg =>
              by_cases h : i.val < 139614
              case pos =>
                have hir : i = (139613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139613
              case neg =>
                have hir : i = (139614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139614
    case neg =>
      by_cases h : i.val < 139627
      case pos =>
        by_cases h : i.val < 139621
        case pos =>
          by_cases h : i.val < 139618
          case pos =>
            by_cases h : i.val < 139616
            case pos =>
              have hir : i = (139615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139615
            case neg =>
              by_cases h : i.val < 139617
              case pos =>
                have hir : i = (139616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139616
              case neg =>
                have hir : i = (139617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139617
          case neg =>
            by_cases h : i.val < 139619
            case pos =>
              have hir : i = (139618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139618
            case neg =>
              by_cases h : i.val < 139620
              case pos =>
                have hir : i = (139619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139619
              case neg =>
                have hir : i = (139620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139620
        case neg =>
          by_cases h : i.val < 139624
          case pos =>
            by_cases h : i.val < 139622
            case pos =>
              have hir : i = (139621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139621
            case neg =>
              by_cases h : i.val < 139623
              case pos =>
                have hir : i = (139622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139622
              case neg =>
                have hir : i = (139623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139623
          case neg =>
            by_cases h : i.val < 139625
            case pos =>
              have hir : i = (139624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139624
            case neg =>
              by_cases h : i.val < 139626
              case pos =>
                have hir : i = (139625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139625
              case neg =>
                have hir : i = (139626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139626
      case neg =>
        by_cases h : i.val < 139633
        case pos =>
          by_cases h : i.val < 139630
          case pos =>
            by_cases h : i.val < 139628
            case pos =>
              have hir : i = (139627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139627
            case neg =>
              by_cases h : i.val < 139629
              case pos =>
                have hir : i = (139628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139628
              case neg =>
                have hir : i = (139629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139629
          case neg =>
            by_cases h : i.val < 139631
            case pos =>
              have hir : i = (139630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139630
            case neg =>
              by_cases h : i.val < 139632
              case pos =>
                have hir : i = (139631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139631
              case neg =>
                have hir : i = (139632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139632
        case neg =>
          by_cases h : i.val < 139636
          case pos =>
            by_cases h : i.val < 139634
            case pos =>
              have hir : i = (139633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_139633
            case neg =>
              by_cases h : i.val < 139635
              case pos =>
                have hir : i = (139634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139634
              case neg =>
                have hir : i = (139635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139635
          case neg =>
            by_cases h : i.val < 139638
            case pos =>
              by_cases h : i.val < 139637
              case pos =>
                have hir : i = (139636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139636
              case neg =>
                have hir : i = (139637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139637
            case neg =>
              by_cases h : i.val < 139639
              case pos =>
                have hir : i = (139638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139638
              case neg =>
                have hir : i = (139639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_139639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I059

end Elkies28.K28ScalarFactorization.Intervals
