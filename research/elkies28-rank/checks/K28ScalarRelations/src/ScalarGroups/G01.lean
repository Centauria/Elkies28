import ScalarRows.H009
import ScalarRows.H010
import ScalarRows.H011
import ScalarRows.H012
import ScalarRows.H013
import ScalarRows.H014
import ScalarRows.H015
import ScalarRows.H016
import ScalarRows.H017
import ScalarRows.H018
import ScalarRows.H019

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [134640,134740). -/
theorem I010 (i : Fin 149155) (hlo : 134640 ≤ i.val) (hhi : i.val < 134740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 134690
  case pos =>
    by_cases h : i.val < 134665
    case pos =>
      by_cases h : i.val < 134652
      case pos =>
        by_cases h : i.val < 134646
        case pos =>
          by_cases h : i.val < 134643
          case pos =>
            by_cases h : i.val < 134641
            case pos =>
              have hir : i = (134640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134640
            case neg =>
              by_cases h : i.val < 134642
              case pos =>
                have hir : i = (134641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134641
              case neg =>
                have hir : i = (134642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134642
          case neg =>
            by_cases h : i.val < 134644
            case pos =>
              have hir : i = (134643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134643
            case neg =>
              by_cases h : i.val < 134645
              case pos =>
                have hir : i = (134644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134644
              case neg =>
                have hir : i = (134645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134645
        case neg =>
          by_cases h : i.val < 134649
          case pos =>
            by_cases h : i.val < 134647
            case pos =>
              have hir : i = (134646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134646
            case neg =>
              by_cases h : i.val < 134648
              case pos =>
                have hir : i = (134647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134647
              case neg =>
                have hir : i = (134648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134648
          case neg =>
            by_cases h : i.val < 134650
            case pos =>
              have hir : i = (134649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134649
            case neg =>
              by_cases h : i.val < 134651
              case pos =>
                have hir : i = (134650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134650
              case neg =>
                have hir : i = (134651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134651
      case neg =>
        by_cases h : i.val < 134658
        case pos =>
          by_cases h : i.val < 134655
          case pos =>
            by_cases h : i.val < 134653
            case pos =>
              have hir : i = (134652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134652
            case neg =>
              by_cases h : i.val < 134654
              case pos =>
                have hir : i = (134653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134653
              case neg =>
                have hir : i = (134654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134654
          case neg =>
            by_cases h : i.val < 134656
            case pos =>
              have hir : i = (134655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134655
            case neg =>
              by_cases h : i.val < 134657
              case pos =>
                have hir : i = (134656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134656
              case neg =>
                have hir : i = (134657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134657
        case neg =>
          by_cases h : i.val < 134661
          case pos =>
            by_cases h : i.val < 134659
            case pos =>
              have hir : i = (134658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134658
            case neg =>
              by_cases h : i.val < 134660
              case pos =>
                have hir : i = (134659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134659
              case neg =>
                have hir : i = (134660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134660
          case neg =>
            by_cases h : i.val < 134663
            case pos =>
              by_cases h : i.val < 134662
              case pos =>
                have hir : i = (134661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134661
              case neg =>
                have hir : i = (134662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134662
            case neg =>
              by_cases h : i.val < 134664
              case pos =>
                have hir : i = (134663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134663
              case neg =>
                have hir : i = (134664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134664
    case neg =>
      by_cases h : i.val < 134677
      case pos =>
        by_cases h : i.val < 134671
        case pos =>
          by_cases h : i.val < 134668
          case pos =>
            by_cases h : i.val < 134666
            case pos =>
              have hir : i = (134665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134665
            case neg =>
              by_cases h : i.val < 134667
              case pos =>
                have hir : i = (134666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134666
              case neg =>
                have hir : i = (134667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134667
          case neg =>
            by_cases h : i.val < 134669
            case pos =>
              have hir : i = (134668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134668
            case neg =>
              by_cases h : i.val < 134670
              case pos =>
                have hir : i = (134669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134669
              case neg =>
                have hir : i = (134670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134670
        case neg =>
          by_cases h : i.val < 134674
          case pos =>
            by_cases h : i.val < 134672
            case pos =>
              have hir : i = (134671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134671
            case neg =>
              by_cases h : i.val < 134673
              case pos =>
                have hir : i = (134672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134672
              case neg =>
                have hir : i = (134673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134673
          case neg =>
            by_cases h : i.val < 134675
            case pos =>
              have hir : i = (134674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134674
            case neg =>
              by_cases h : i.val < 134676
              case pos =>
                have hir : i = (134675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134675
              case neg =>
                have hir : i = (134676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134676
      case neg =>
        by_cases h : i.val < 134683
        case pos =>
          by_cases h : i.val < 134680
          case pos =>
            by_cases h : i.val < 134678
            case pos =>
              have hir : i = (134677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134677
            case neg =>
              by_cases h : i.val < 134679
              case pos =>
                have hir : i = (134678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134678
              case neg =>
                have hir : i = (134679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134679
          case neg =>
            by_cases h : i.val < 134681
            case pos =>
              have hir : i = (134680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134680
            case neg =>
              by_cases h : i.val < 134682
              case pos =>
                have hir : i = (134681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134681
              case neg =>
                have hir : i = (134682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134682
        case neg =>
          by_cases h : i.val < 134686
          case pos =>
            by_cases h : i.val < 134684
            case pos =>
              have hir : i = (134683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134683
            case neg =>
              by_cases h : i.val < 134685
              case pos =>
                have hir : i = (134684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134684
              case neg =>
                have hir : i = (134685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134685
          case neg =>
            by_cases h : i.val < 134688
            case pos =>
              by_cases h : i.val < 134687
              case pos =>
                have hir : i = (134686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134686
              case neg =>
                have hir : i = (134687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134687
            case neg =>
              by_cases h : i.val < 134689
              case pos =>
                have hir : i = (134688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134688
              case neg =>
                have hir : i = (134689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134689
  case neg =>
    by_cases h : i.val < 134715
    case pos =>
      by_cases h : i.val < 134702
      case pos =>
        by_cases h : i.val < 134696
        case pos =>
          by_cases h : i.val < 134693
          case pos =>
            by_cases h : i.val < 134691
            case pos =>
              have hir : i = (134690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134690
            case neg =>
              by_cases h : i.val < 134692
              case pos =>
                have hir : i = (134691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134691
              case neg =>
                have hir : i = (134692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134692
          case neg =>
            by_cases h : i.val < 134694
            case pos =>
              have hir : i = (134693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134693
            case neg =>
              by_cases h : i.val < 134695
              case pos =>
                have hir : i = (134694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134694
              case neg =>
                have hir : i = (134695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134695
        case neg =>
          by_cases h : i.val < 134699
          case pos =>
            by_cases h : i.val < 134697
            case pos =>
              have hir : i = (134696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134696
            case neg =>
              by_cases h : i.val < 134698
              case pos =>
                have hir : i = (134697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134697
              case neg =>
                have hir : i = (134698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134698
          case neg =>
            by_cases h : i.val < 134700
            case pos =>
              have hir : i = (134699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134699
            case neg =>
              by_cases h : i.val < 134701
              case pos =>
                have hir : i = (134700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134700
              case neg =>
                have hir : i = (134701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134701
      case neg =>
        by_cases h : i.val < 134708
        case pos =>
          by_cases h : i.val < 134705
          case pos =>
            by_cases h : i.val < 134703
            case pos =>
              have hir : i = (134702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134702
            case neg =>
              by_cases h : i.val < 134704
              case pos =>
                have hir : i = (134703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134703
              case neg =>
                have hir : i = (134704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134704
          case neg =>
            by_cases h : i.val < 134706
            case pos =>
              have hir : i = (134705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134705
            case neg =>
              by_cases h : i.val < 134707
              case pos =>
                have hir : i = (134706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134706
              case neg =>
                have hir : i = (134707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134707
        case neg =>
          by_cases h : i.val < 134711
          case pos =>
            by_cases h : i.val < 134709
            case pos =>
              have hir : i = (134708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134708
            case neg =>
              by_cases h : i.val < 134710
              case pos =>
                have hir : i = (134709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134709
              case neg =>
                have hir : i = (134710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134710
          case neg =>
            by_cases h : i.val < 134713
            case pos =>
              by_cases h : i.val < 134712
              case pos =>
                have hir : i = (134711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134711
              case neg =>
                have hir : i = (134712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134712
            case neg =>
              by_cases h : i.val < 134714
              case pos =>
                have hir : i = (134713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134713
              case neg =>
                have hir : i = (134714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134714
    case neg =>
      by_cases h : i.val < 134727
      case pos =>
        by_cases h : i.val < 134721
        case pos =>
          by_cases h : i.val < 134718
          case pos =>
            by_cases h : i.val < 134716
            case pos =>
              have hir : i = (134715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134715
            case neg =>
              by_cases h : i.val < 134717
              case pos =>
                have hir : i = (134716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134716
              case neg =>
                have hir : i = (134717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134717
          case neg =>
            by_cases h : i.val < 134719
            case pos =>
              have hir : i = (134718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134718
            case neg =>
              by_cases h : i.val < 134720
              case pos =>
                have hir : i = (134719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134719
              case neg =>
                have hir : i = (134720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134720
        case neg =>
          by_cases h : i.val < 134724
          case pos =>
            by_cases h : i.val < 134722
            case pos =>
              have hir : i = (134721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134721
            case neg =>
              by_cases h : i.val < 134723
              case pos =>
                have hir : i = (134722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134722
              case neg =>
                have hir : i = (134723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134723
          case neg =>
            by_cases h : i.val < 134725
            case pos =>
              have hir : i = (134724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134724
            case neg =>
              by_cases h : i.val < 134726
              case pos =>
                have hir : i = (134725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134725
              case neg =>
                have hir : i = (134726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134726
      case neg =>
        by_cases h : i.val < 134733
        case pos =>
          by_cases h : i.val < 134730
          case pos =>
            by_cases h : i.val < 134728
            case pos =>
              have hir : i = (134727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134727
            case neg =>
              by_cases h : i.val < 134729
              case pos =>
                have hir : i = (134728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134728
              case neg =>
                have hir : i = (134729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134729
          case neg =>
            by_cases h : i.val < 134731
            case pos =>
              have hir : i = (134730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134730
            case neg =>
              by_cases h : i.val < 134732
              case pos =>
                have hir : i = (134731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134731
              case neg =>
                have hir : i = (134732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134732
        case neg =>
          by_cases h : i.val < 134736
          case pos =>
            by_cases h : i.val < 134734
            case pos =>
              have hir : i = (134733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134733
            case neg =>
              by_cases h : i.val < 134735
              case pos =>
                have hir : i = (134734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134734
              case neg =>
                have hir : i = (134735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134735
          case neg =>
            by_cases h : i.val < 134738
            case pos =>
              by_cases h : i.val < 134737
              case pos =>
                have hir : i = (134736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134736
              case neg =>
                have hir : i = (134737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134737
            case neg =>
              by_cases h : i.val < 134739
              case pos =>
                have hir : i = (134738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134738
              case neg =>
                have hir : i = (134739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I010

/-- The complete scalar relation interval [134740,134840). -/
theorem I011 (i : Fin 149155) (hlo : 134740 ≤ i.val) (hhi : i.val < 134840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 134790
  case pos =>
    by_cases h : i.val < 134765
    case pos =>
      by_cases h : i.val < 134752
      case pos =>
        by_cases h : i.val < 134746
        case pos =>
          by_cases h : i.val < 134743
          case pos =>
            by_cases h : i.val < 134741
            case pos =>
              have hir : i = (134740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134740
            case neg =>
              by_cases h : i.val < 134742
              case pos =>
                have hir : i = (134741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134741
              case neg =>
                have hir : i = (134742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134742
          case neg =>
            by_cases h : i.val < 134744
            case pos =>
              have hir : i = (134743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134743
            case neg =>
              by_cases h : i.val < 134745
              case pos =>
                have hir : i = (134744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134744
              case neg =>
                have hir : i = (134745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134745
        case neg =>
          by_cases h : i.val < 134749
          case pos =>
            by_cases h : i.val < 134747
            case pos =>
              have hir : i = (134746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134746
            case neg =>
              by_cases h : i.val < 134748
              case pos =>
                have hir : i = (134747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134747
              case neg =>
                have hir : i = (134748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134748
          case neg =>
            by_cases h : i.val < 134750
            case pos =>
              have hir : i = (134749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134749
            case neg =>
              by_cases h : i.val < 134751
              case pos =>
                have hir : i = (134750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134750
              case neg =>
                have hir : i = (134751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134751
      case neg =>
        by_cases h : i.val < 134758
        case pos =>
          by_cases h : i.val < 134755
          case pos =>
            by_cases h : i.val < 134753
            case pos =>
              have hir : i = (134752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134752
            case neg =>
              by_cases h : i.val < 134754
              case pos =>
                have hir : i = (134753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134753
              case neg =>
                have hir : i = (134754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134754
          case neg =>
            by_cases h : i.val < 134756
            case pos =>
              have hir : i = (134755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134755
            case neg =>
              by_cases h : i.val < 134757
              case pos =>
                have hir : i = (134756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134756
              case neg =>
                have hir : i = (134757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134757
        case neg =>
          by_cases h : i.val < 134761
          case pos =>
            by_cases h : i.val < 134759
            case pos =>
              have hir : i = (134758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134758
            case neg =>
              by_cases h : i.val < 134760
              case pos =>
                have hir : i = (134759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134759
              case neg =>
                have hir : i = (134760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134760
          case neg =>
            by_cases h : i.val < 134763
            case pos =>
              by_cases h : i.val < 134762
              case pos =>
                have hir : i = (134761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134761
              case neg =>
                have hir : i = (134762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134762
            case neg =>
              by_cases h : i.val < 134764
              case pos =>
                have hir : i = (134763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134763
              case neg =>
                have hir : i = (134764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134764
    case neg =>
      by_cases h : i.val < 134777
      case pos =>
        by_cases h : i.val < 134771
        case pos =>
          by_cases h : i.val < 134768
          case pos =>
            by_cases h : i.val < 134766
            case pos =>
              have hir : i = (134765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134765
            case neg =>
              by_cases h : i.val < 134767
              case pos =>
                have hir : i = (134766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134766
              case neg =>
                have hir : i = (134767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134767
          case neg =>
            by_cases h : i.val < 134769
            case pos =>
              have hir : i = (134768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134768
            case neg =>
              by_cases h : i.val < 134770
              case pos =>
                have hir : i = (134769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134769
              case neg =>
                have hir : i = (134770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134770
        case neg =>
          by_cases h : i.val < 134774
          case pos =>
            by_cases h : i.val < 134772
            case pos =>
              have hir : i = (134771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134771
            case neg =>
              by_cases h : i.val < 134773
              case pos =>
                have hir : i = (134772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134772
              case neg =>
                have hir : i = (134773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134773
          case neg =>
            by_cases h : i.val < 134775
            case pos =>
              have hir : i = (134774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134774
            case neg =>
              by_cases h : i.val < 134776
              case pos =>
                have hir : i = (134775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134775
              case neg =>
                have hir : i = (134776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134776
      case neg =>
        by_cases h : i.val < 134783
        case pos =>
          by_cases h : i.val < 134780
          case pos =>
            by_cases h : i.val < 134778
            case pos =>
              have hir : i = (134777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134777
            case neg =>
              by_cases h : i.val < 134779
              case pos =>
                have hir : i = (134778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134778
              case neg =>
                have hir : i = (134779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134779
          case neg =>
            by_cases h : i.val < 134781
            case pos =>
              have hir : i = (134780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134780
            case neg =>
              by_cases h : i.val < 134782
              case pos =>
                have hir : i = (134781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134781
              case neg =>
                have hir : i = (134782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134782
        case neg =>
          by_cases h : i.val < 134786
          case pos =>
            by_cases h : i.val < 134784
            case pos =>
              have hir : i = (134783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134783
            case neg =>
              by_cases h : i.val < 134785
              case pos =>
                have hir : i = (134784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134784
              case neg =>
                have hir : i = (134785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134785
          case neg =>
            by_cases h : i.val < 134788
            case pos =>
              by_cases h : i.val < 134787
              case pos =>
                have hir : i = (134786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134786
              case neg =>
                have hir : i = (134787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134787
            case neg =>
              by_cases h : i.val < 134789
              case pos =>
                have hir : i = (134788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134788
              case neg =>
                have hir : i = (134789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134789
  case neg =>
    by_cases h : i.val < 134815
    case pos =>
      by_cases h : i.val < 134802
      case pos =>
        by_cases h : i.val < 134796
        case pos =>
          by_cases h : i.val < 134793
          case pos =>
            by_cases h : i.val < 134791
            case pos =>
              have hir : i = (134790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134790
            case neg =>
              by_cases h : i.val < 134792
              case pos =>
                have hir : i = (134791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134791
              case neg =>
                have hir : i = (134792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134792
          case neg =>
            by_cases h : i.val < 134794
            case pos =>
              have hir : i = (134793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134793
            case neg =>
              by_cases h : i.val < 134795
              case pos =>
                have hir : i = (134794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134794
              case neg =>
                have hir : i = (134795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134795
        case neg =>
          by_cases h : i.val < 134799
          case pos =>
            by_cases h : i.val < 134797
            case pos =>
              have hir : i = (134796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134796
            case neg =>
              by_cases h : i.val < 134798
              case pos =>
                have hir : i = (134797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134797
              case neg =>
                have hir : i = (134798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134798
          case neg =>
            by_cases h : i.val < 134800
            case pos =>
              have hir : i = (134799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134799
            case neg =>
              by_cases h : i.val < 134801
              case pos =>
                have hir : i = (134800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134800
              case neg =>
                have hir : i = (134801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134801
      case neg =>
        by_cases h : i.val < 134808
        case pos =>
          by_cases h : i.val < 134805
          case pos =>
            by_cases h : i.val < 134803
            case pos =>
              have hir : i = (134802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134802
            case neg =>
              by_cases h : i.val < 134804
              case pos =>
                have hir : i = (134803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134803
              case neg =>
                have hir : i = (134804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134804
          case neg =>
            by_cases h : i.val < 134806
            case pos =>
              have hir : i = (134805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134805
            case neg =>
              by_cases h : i.val < 134807
              case pos =>
                have hir : i = (134806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134806
              case neg =>
                have hir : i = (134807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134807
        case neg =>
          by_cases h : i.val < 134811
          case pos =>
            by_cases h : i.val < 134809
            case pos =>
              have hir : i = (134808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134808
            case neg =>
              by_cases h : i.val < 134810
              case pos =>
                have hir : i = (134809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134809
              case neg =>
                have hir : i = (134810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134810
          case neg =>
            by_cases h : i.val < 134813
            case pos =>
              by_cases h : i.val < 134812
              case pos =>
                have hir : i = (134811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134811
              case neg =>
                have hir : i = (134812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134812
            case neg =>
              by_cases h : i.val < 134814
              case pos =>
                have hir : i = (134813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134813
              case neg =>
                have hir : i = (134814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134814
    case neg =>
      by_cases h : i.val < 134827
      case pos =>
        by_cases h : i.val < 134821
        case pos =>
          by_cases h : i.val < 134818
          case pos =>
            by_cases h : i.val < 134816
            case pos =>
              have hir : i = (134815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134815
            case neg =>
              by_cases h : i.val < 134817
              case pos =>
                have hir : i = (134816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134816
              case neg =>
                have hir : i = (134817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134817
          case neg =>
            by_cases h : i.val < 134819
            case pos =>
              have hir : i = (134818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134818
            case neg =>
              by_cases h : i.val < 134820
              case pos =>
                have hir : i = (134819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134819
              case neg =>
                have hir : i = (134820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134820
        case neg =>
          by_cases h : i.val < 134824
          case pos =>
            by_cases h : i.val < 134822
            case pos =>
              have hir : i = (134821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134821
            case neg =>
              by_cases h : i.val < 134823
              case pos =>
                have hir : i = (134822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134822
              case neg =>
                have hir : i = (134823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134823
          case neg =>
            by_cases h : i.val < 134825
            case pos =>
              have hir : i = (134824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134824
            case neg =>
              by_cases h : i.val < 134826
              case pos =>
                have hir : i = (134825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134825
              case neg =>
                have hir : i = (134826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134826
      case neg =>
        by_cases h : i.val < 134833
        case pos =>
          by_cases h : i.val < 134830
          case pos =>
            by_cases h : i.val < 134828
            case pos =>
              have hir : i = (134827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134827
            case neg =>
              by_cases h : i.val < 134829
              case pos =>
                have hir : i = (134828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134828
              case neg =>
                have hir : i = (134829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134829
          case neg =>
            by_cases h : i.val < 134831
            case pos =>
              have hir : i = (134830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134830
            case neg =>
              by_cases h : i.val < 134832
              case pos =>
                have hir : i = (134831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134831
              case neg =>
                have hir : i = (134832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134832
        case neg =>
          by_cases h : i.val < 134836
          case pos =>
            by_cases h : i.val < 134834
            case pos =>
              have hir : i = (134833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134833
            case neg =>
              by_cases h : i.val < 134835
              case pos =>
                have hir : i = (134834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134834
              case neg =>
                have hir : i = (134835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134835
          case neg =>
            by_cases h : i.val < 134838
            case pos =>
              by_cases h : i.val < 134837
              case pos =>
                have hir : i = (134836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134836
              case neg =>
                have hir : i = (134837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134837
            case neg =>
              by_cases h : i.val < 134839
              case pos =>
                have hir : i = (134838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134838
              case neg =>
                have hir : i = (134839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I011

/-- The complete scalar relation interval [134840,134940). -/
theorem I012 (i : Fin 149155) (hlo : 134840 ≤ i.val) (hhi : i.val < 134940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 134890
  case pos =>
    by_cases h : i.val < 134865
    case pos =>
      by_cases h : i.val < 134852
      case pos =>
        by_cases h : i.val < 134846
        case pos =>
          by_cases h : i.val < 134843
          case pos =>
            by_cases h : i.val < 134841
            case pos =>
              have hir : i = (134840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134840
            case neg =>
              by_cases h : i.val < 134842
              case pos =>
                have hir : i = (134841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134841
              case neg =>
                have hir : i = (134842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134842
          case neg =>
            by_cases h : i.val < 134844
            case pos =>
              have hir : i = (134843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134843
            case neg =>
              by_cases h : i.val < 134845
              case pos =>
                have hir : i = (134844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134844
              case neg =>
                have hir : i = (134845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134845
        case neg =>
          by_cases h : i.val < 134849
          case pos =>
            by_cases h : i.val < 134847
            case pos =>
              have hir : i = (134846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134846
            case neg =>
              by_cases h : i.val < 134848
              case pos =>
                have hir : i = (134847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134847
              case neg =>
                have hir : i = (134848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134848
          case neg =>
            by_cases h : i.val < 134850
            case pos =>
              have hir : i = (134849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134849
            case neg =>
              by_cases h : i.val < 134851
              case pos =>
                have hir : i = (134850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134850
              case neg =>
                have hir : i = (134851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134851
      case neg =>
        by_cases h : i.val < 134858
        case pos =>
          by_cases h : i.val < 134855
          case pos =>
            by_cases h : i.val < 134853
            case pos =>
              have hir : i = (134852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134852
            case neg =>
              by_cases h : i.val < 134854
              case pos =>
                have hir : i = (134853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134853
              case neg =>
                have hir : i = (134854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134854
          case neg =>
            by_cases h : i.val < 134856
            case pos =>
              have hir : i = (134855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134855
            case neg =>
              by_cases h : i.val < 134857
              case pos =>
                have hir : i = (134856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134856
              case neg =>
                have hir : i = (134857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134857
        case neg =>
          by_cases h : i.val < 134861
          case pos =>
            by_cases h : i.val < 134859
            case pos =>
              have hir : i = (134858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134858
            case neg =>
              by_cases h : i.val < 134860
              case pos =>
                have hir : i = (134859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134859
              case neg =>
                have hir : i = (134860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134860
          case neg =>
            by_cases h : i.val < 134863
            case pos =>
              by_cases h : i.val < 134862
              case pos =>
                have hir : i = (134861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134861
              case neg =>
                have hir : i = (134862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134862
            case neg =>
              by_cases h : i.val < 134864
              case pos =>
                have hir : i = (134863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134863
              case neg =>
                have hir : i = (134864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134864
    case neg =>
      by_cases h : i.val < 134877
      case pos =>
        by_cases h : i.val < 134871
        case pos =>
          by_cases h : i.val < 134868
          case pos =>
            by_cases h : i.val < 134866
            case pos =>
              have hir : i = (134865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134865
            case neg =>
              by_cases h : i.val < 134867
              case pos =>
                have hir : i = (134866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134866
              case neg =>
                have hir : i = (134867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134867
          case neg =>
            by_cases h : i.val < 134869
            case pos =>
              have hir : i = (134868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134868
            case neg =>
              by_cases h : i.val < 134870
              case pos =>
                have hir : i = (134869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134869
              case neg =>
                have hir : i = (134870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134870
        case neg =>
          by_cases h : i.val < 134874
          case pos =>
            by_cases h : i.val < 134872
            case pos =>
              have hir : i = (134871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134871
            case neg =>
              by_cases h : i.val < 134873
              case pos =>
                have hir : i = (134872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134872
              case neg =>
                have hir : i = (134873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134873
          case neg =>
            by_cases h : i.val < 134875
            case pos =>
              have hir : i = (134874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134874
            case neg =>
              by_cases h : i.val < 134876
              case pos =>
                have hir : i = (134875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134875
              case neg =>
                have hir : i = (134876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134876
      case neg =>
        by_cases h : i.val < 134883
        case pos =>
          by_cases h : i.val < 134880
          case pos =>
            by_cases h : i.val < 134878
            case pos =>
              have hir : i = (134877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134877
            case neg =>
              by_cases h : i.val < 134879
              case pos =>
                have hir : i = (134878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134878
              case neg =>
                have hir : i = (134879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134879
          case neg =>
            by_cases h : i.val < 134881
            case pos =>
              have hir : i = (134880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134880
            case neg =>
              by_cases h : i.val < 134882
              case pos =>
                have hir : i = (134881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134881
              case neg =>
                have hir : i = (134882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134882
        case neg =>
          by_cases h : i.val < 134886
          case pos =>
            by_cases h : i.val < 134884
            case pos =>
              have hir : i = (134883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134883
            case neg =>
              by_cases h : i.val < 134885
              case pos =>
                have hir : i = (134884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134884
              case neg =>
                have hir : i = (134885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134885
          case neg =>
            by_cases h : i.val < 134888
            case pos =>
              by_cases h : i.val < 134887
              case pos =>
                have hir : i = (134886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134886
              case neg =>
                have hir : i = (134887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134887
            case neg =>
              by_cases h : i.val < 134889
              case pos =>
                have hir : i = (134888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134888
              case neg =>
                have hir : i = (134889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134889
  case neg =>
    by_cases h : i.val < 134915
    case pos =>
      by_cases h : i.val < 134902
      case pos =>
        by_cases h : i.val < 134896
        case pos =>
          by_cases h : i.val < 134893
          case pos =>
            by_cases h : i.val < 134891
            case pos =>
              have hir : i = (134890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134890
            case neg =>
              by_cases h : i.val < 134892
              case pos =>
                have hir : i = (134891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134891
              case neg =>
                have hir : i = (134892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134892
          case neg =>
            by_cases h : i.val < 134894
            case pos =>
              have hir : i = (134893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134893
            case neg =>
              by_cases h : i.val < 134895
              case pos =>
                have hir : i = (134894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134894
              case neg =>
                have hir : i = (134895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134895
        case neg =>
          by_cases h : i.val < 134899
          case pos =>
            by_cases h : i.val < 134897
            case pos =>
              have hir : i = (134896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134896
            case neg =>
              by_cases h : i.val < 134898
              case pos =>
                have hir : i = (134897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134897
              case neg =>
                have hir : i = (134898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134898
          case neg =>
            by_cases h : i.val < 134900
            case pos =>
              have hir : i = (134899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134899
            case neg =>
              by_cases h : i.val < 134901
              case pos =>
                have hir : i = (134900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134900
              case neg =>
                have hir : i = (134901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134901
      case neg =>
        by_cases h : i.val < 134908
        case pos =>
          by_cases h : i.val < 134905
          case pos =>
            by_cases h : i.val < 134903
            case pos =>
              have hir : i = (134902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134902
            case neg =>
              by_cases h : i.val < 134904
              case pos =>
                have hir : i = (134903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134903
              case neg =>
                have hir : i = (134904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134904
          case neg =>
            by_cases h : i.val < 134906
            case pos =>
              have hir : i = (134905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134905
            case neg =>
              by_cases h : i.val < 134907
              case pos =>
                have hir : i = (134906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134906
              case neg =>
                have hir : i = (134907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134907
        case neg =>
          by_cases h : i.val < 134911
          case pos =>
            by_cases h : i.val < 134909
            case pos =>
              have hir : i = (134908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134908
            case neg =>
              by_cases h : i.val < 134910
              case pos =>
                have hir : i = (134909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134909
              case neg =>
                have hir : i = (134910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134910
          case neg =>
            by_cases h : i.val < 134913
            case pos =>
              by_cases h : i.val < 134912
              case pos =>
                have hir : i = (134911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134911
              case neg =>
                have hir : i = (134912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134912
            case neg =>
              by_cases h : i.val < 134914
              case pos =>
                have hir : i = (134913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134913
              case neg =>
                have hir : i = (134914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134914
    case neg =>
      by_cases h : i.val < 134927
      case pos =>
        by_cases h : i.val < 134921
        case pos =>
          by_cases h : i.val < 134918
          case pos =>
            by_cases h : i.val < 134916
            case pos =>
              have hir : i = (134915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134915
            case neg =>
              by_cases h : i.val < 134917
              case pos =>
                have hir : i = (134916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134916
              case neg =>
                have hir : i = (134917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134917
          case neg =>
            by_cases h : i.val < 134919
            case pos =>
              have hir : i = (134918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134918
            case neg =>
              by_cases h : i.val < 134920
              case pos =>
                have hir : i = (134919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134919
              case neg =>
                have hir : i = (134920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134920
        case neg =>
          by_cases h : i.val < 134924
          case pos =>
            by_cases h : i.val < 134922
            case pos =>
              have hir : i = (134921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134921
            case neg =>
              by_cases h : i.val < 134923
              case pos =>
                have hir : i = (134922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134922
              case neg =>
                have hir : i = (134923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134923
          case neg =>
            by_cases h : i.val < 134925
            case pos =>
              have hir : i = (134924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134924
            case neg =>
              by_cases h : i.val < 134926
              case pos =>
                have hir : i = (134925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134925
              case neg =>
                have hir : i = (134926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134926
      case neg =>
        by_cases h : i.val < 134933
        case pos =>
          by_cases h : i.val < 134930
          case pos =>
            by_cases h : i.val < 134928
            case pos =>
              have hir : i = (134927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134927
            case neg =>
              by_cases h : i.val < 134929
              case pos =>
                have hir : i = (134928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134928
              case neg =>
                have hir : i = (134929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134929
          case neg =>
            by_cases h : i.val < 134931
            case pos =>
              have hir : i = (134930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134930
            case neg =>
              by_cases h : i.val < 134932
              case pos =>
                have hir : i = (134931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134931
              case neg =>
                have hir : i = (134932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134932
        case neg =>
          by_cases h : i.val < 134936
          case pos =>
            by_cases h : i.val < 134934
            case pos =>
              have hir : i = (134933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134933
            case neg =>
              by_cases h : i.val < 134935
              case pos =>
                have hir : i = (134934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134934
              case neg =>
                have hir : i = (134935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134935
          case neg =>
            by_cases h : i.val < 134938
            case pos =>
              by_cases h : i.val < 134937
              case pos =>
                have hir : i = (134936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134936
              case neg =>
                have hir : i = (134937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134937
            case neg =>
              by_cases h : i.val < 134939
              case pos =>
                have hir : i = (134938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134938
              case neg =>
                have hir : i = (134939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I012

/-- The complete scalar relation interval [134940,135040). -/
theorem I013 (i : Fin 149155) (hlo : 134940 ≤ i.val) (hhi : i.val < 135040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 134990
  case pos =>
    by_cases h : i.val < 134965
    case pos =>
      by_cases h : i.val < 134952
      case pos =>
        by_cases h : i.val < 134946
        case pos =>
          by_cases h : i.val < 134943
          case pos =>
            by_cases h : i.val < 134941
            case pos =>
              have hir : i = (134940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134940
            case neg =>
              by_cases h : i.val < 134942
              case pos =>
                have hir : i = (134941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134941
              case neg =>
                have hir : i = (134942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134942
          case neg =>
            by_cases h : i.val < 134944
            case pos =>
              have hir : i = (134943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134943
            case neg =>
              by_cases h : i.val < 134945
              case pos =>
                have hir : i = (134944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134944
              case neg =>
                have hir : i = (134945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134945
        case neg =>
          by_cases h : i.val < 134949
          case pos =>
            by_cases h : i.val < 134947
            case pos =>
              have hir : i = (134946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134946
            case neg =>
              by_cases h : i.val < 134948
              case pos =>
                have hir : i = (134947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134947
              case neg =>
                have hir : i = (134948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134948
          case neg =>
            by_cases h : i.val < 134950
            case pos =>
              have hir : i = (134949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134949
            case neg =>
              by_cases h : i.val < 134951
              case pos =>
                have hir : i = (134950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134950
              case neg =>
                have hir : i = (134951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134951
      case neg =>
        by_cases h : i.val < 134958
        case pos =>
          by_cases h : i.val < 134955
          case pos =>
            by_cases h : i.val < 134953
            case pos =>
              have hir : i = (134952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134952
            case neg =>
              by_cases h : i.val < 134954
              case pos =>
                have hir : i = (134953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134953
              case neg =>
                have hir : i = (134954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134954
          case neg =>
            by_cases h : i.val < 134956
            case pos =>
              have hir : i = (134955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134955
            case neg =>
              by_cases h : i.val < 134957
              case pos =>
                have hir : i = (134956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134956
              case neg =>
                have hir : i = (134957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134957
        case neg =>
          by_cases h : i.val < 134961
          case pos =>
            by_cases h : i.val < 134959
            case pos =>
              have hir : i = (134958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134958
            case neg =>
              by_cases h : i.val < 134960
              case pos =>
                have hir : i = (134959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134959
              case neg =>
                have hir : i = (134960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134960
          case neg =>
            by_cases h : i.val < 134963
            case pos =>
              by_cases h : i.val < 134962
              case pos =>
                have hir : i = (134961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134961
              case neg =>
                have hir : i = (134962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134962
            case neg =>
              by_cases h : i.val < 134964
              case pos =>
                have hir : i = (134963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134963
              case neg =>
                have hir : i = (134964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134964
    case neg =>
      by_cases h : i.val < 134977
      case pos =>
        by_cases h : i.val < 134971
        case pos =>
          by_cases h : i.val < 134968
          case pos =>
            by_cases h : i.val < 134966
            case pos =>
              have hir : i = (134965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134965
            case neg =>
              by_cases h : i.val < 134967
              case pos =>
                have hir : i = (134966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134966
              case neg =>
                have hir : i = (134967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134967
          case neg =>
            by_cases h : i.val < 134969
            case pos =>
              have hir : i = (134968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134968
            case neg =>
              by_cases h : i.val < 134970
              case pos =>
                have hir : i = (134969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134969
              case neg =>
                have hir : i = (134970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134970
        case neg =>
          by_cases h : i.val < 134974
          case pos =>
            by_cases h : i.val < 134972
            case pos =>
              have hir : i = (134971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134971
            case neg =>
              by_cases h : i.val < 134973
              case pos =>
                have hir : i = (134972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134972
              case neg =>
                have hir : i = (134973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134973
          case neg =>
            by_cases h : i.val < 134975
            case pos =>
              have hir : i = (134974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134974
            case neg =>
              by_cases h : i.val < 134976
              case pos =>
                have hir : i = (134975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134975
              case neg =>
                have hir : i = (134976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134976
      case neg =>
        by_cases h : i.val < 134983
        case pos =>
          by_cases h : i.val < 134980
          case pos =>
            by_cases h : i.val < 134978
            case pos =>
              have hir : i = (134977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134977
            case neg =>
              by_cases h : i.val < 134979
              case pos =>
                have hir : i = (134978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134978
              case neg =>
                have hir : i = (134979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134979
          case neg =>
            by_cases h : i.val < 134981
            case pos =>
              have hir : i = (134980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134980
            case neg =>
              by_cases h : i.val < 134982
              case pos =>
                have hir : i = (134981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134981
              case neg =>
                have hir : i = (134982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134982
        case neg =>
          by_cases h : i.val < 134986
          case pos =>
            by_cases h : i.val < 134984
            case pos =>
              have hir : i = (134983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134983
            case neg =>
              by_cases h : i.val < 134985
              case pos =>
                have hir : i = (134984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134984
              case neg =>
                have hir : i = (134985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134985
          case neg =>
            by_cases h : i.val < 134988
            case pos =>
              by_cases h : i.val < 134987
              case pos =>
                have hir : i = (134986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134986
              case neg =>
                have hir : i = (134987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134987
            case neg =>
              by_cases h : i.val < 134989
              case pos =>
                have hir : i = (134988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134988
              case neg =>
                have hir : i = (134989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134989
  case neg =>
    by_cases h : i.val < 135015
    case pos =>
      by_cases h : i.val < 135002
      case pos =>
        by_cases h : i.val < 134996
        case pos =>
          by_cases h : i.val < 134993
          case pos =>
            by_cases h : i.val < 134991
            case pos =>
              have hir : i = (134990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134990
            case neg =>
              by_cases h : i.val < 134992
              case pos =>
                have hir : i = (134991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134991
              case neg =>
                have hir : i = (134992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134992
          case neg =>
            by_cases h : i.val < 134994
            case pos =>
              have hir : i = (134993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134993
            case neg =>
              by_cases h : i.val < 134995
              case pos =>
                have hir : i = (134994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134994
              case neg =>
                have hir : i = (134995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134995
        case neg =>
          by_cases h : i.val < 134999
          case pos =>
            by_cases h : i.val < 134997
            case pos =>
              have hir : i = (134996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134996
            case neg =>
              by_cases h : i.val < 134998
              case pos =>
                have hir : i = (134997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134997
              case neg =>
                have hir : i = (134998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134998
          case neg =>
            by_cases h : i.val < 135000
            case pos =>
              have hir : i = (134999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134999
            case neg =>
              by_cases h : i.val < 135001
              case pos =>
                have hir : i = (135000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135000
              case neg =>
                have hir : i = (135001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135001
      case neg =>
        by_cases h : i.val < 135008
        case pos =>
          by_cases h : i.val < 135005
          case pos =>
            by_cases h : i.val < 135003
            case pos =>
              have hir : i = (135002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135002
            case neg =>
              by_cases h : i.val < 135004
              case pos =>
                have hir : i = (135003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135003
              case neg =>
                have hir : i = (135004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135004
          case neg =>
            by_cases h : i.val < 135006
            case pos =>
              have hir : i = (135005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135005
            case neg =>
              by_cases h : i.val < 135007
              case pos =>
                have hir : i = (135006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135006
              case neg =>
                have hir : i = (135007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135007
        case neg =>
          by_cases h : i.val < 135011
          case pos =>
            by_cases h : i.val < 135009
            case pos =>
              have hir : i = (135008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135008
            case neg =>
              by_cases h : i.val < 135010
              case pos =>
                have hir : i = (135009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135009
              case neg =>
                have hir : i = (135010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135010
          case neg =>
            by_cases h : i.val < 135013
            case pos =>
              by_cases h : i.val < 135012
              case pos =>
                have hir : i = (135011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135011
              case neg =>
                have hir : i = (135012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135012
            case neg =>
              by_cases h : i.val < 135014
              case pos =>
                have hir : i = (135013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135013
              case neg =>
                have hir : i = (135014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135014
    case neg =>
      by_cases h : i.val < 135027
      case pos =>
        by_cases h : i.val < 135021
        case pos =>
          by_cases h : i.val < 135018
          case pos =>
            by_cases h : i.val < 135016
            case pos =>
              have hir : i = (135015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135015
            case neg =>
              by_cases h : i.val < 135017
              case pos =>
                have hir : i = (135016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135016
              case neg =>
                have hir : i = (135017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135017
          case neg =>
            by_cases h : i.val < 135019
            case pos =>
              have hir : i = (135018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135018
            case neg =>
              by_cases h : i.val < 135020
              case pos =>
                have hir : i = (135019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135019
              case neg =>
                have hir : i = (135020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135020
        case neg =>
          by_cases h : i.val < 135024
          case pos =>
            by_cases h : i.val < 135022
            case pos =>
              have hir : i = (135021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135021
            case neg =>
              by_cases h : i.val < 135023
              case pos =>
                have hir : i = (135022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135022
              case neg =>
                have hir : i = (135023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135023
          case neg =>
            by_cases h : i.val < 135025
            case pos =>
              have hir : i = (135024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135024
            case neg =>
              by_cases h : i.val < 135026
              case pos =>
                have hir : i = (135025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135025
              case neg =>
                have hir : i = (135026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135026
      case neg =>
        by_cases h : i.val < 135033
        case pos =>
          by_cases h : i.val < 135030
          case pos =>
            by_cases h : i.val < 135028
            case pos =>
              have hir : i = (135027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135027
            case neg =>
              by_cases h : i.val < 135029
              case pos =>
                have hir : i = (135028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135028
              case neg =>
                have hir : i = (135029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135029
          case neg =>
            by_cases h : i.val < 135031
            case pos =>
              have hir : i = (135030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135030
            case neg =>
              by_cases h : i.val < 135032
              case pos =>
                have hir : i = (135031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135031
              case neg =>
                have hir : i = (135032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135032
        case neg =>
          by_cases h : i.val < 135036
          case pos =>
            by_cases h : i.val < 135034
            case pos =>
              have hir : i = (135033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135033
            case neg =>
              by_cases h : i.val < 135035
              case pos =>
                have hir : i = (135034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135034
              case neg =>
                have hir : i = (135035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135035
          case neg =>
            by_cases h : i.val < 135038
            case pos =>
              by_cases h : i.val < 135037
              case pos =>
                have hir : i = (135036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135036
              case neg =>
                have hir : i = (135037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135037
            case neg =>
              by_cases h : i.val < 135039
              case pos =>
                have hir : i = (135038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135038
              case neg =>
                have hir : i = (135039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I013

/-- The complete scalar relation interval [135040,135140). -/
theorem I014 (i : Fin 149155) (hlo : 135040 ≤ i.val) (hhi : i.val < 135140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 135090
  case pos =>
    by_cases h : i.val < 135065
    case pos =>
      by_cases h : i.val < 135052
      case pos =>
        by_cases h : i.val < 135046
        case pos =>
          by_cases h : i.val < 135043
          case pos =>
            by_cases h : i.val < 135041
            case pos =>
              have hir : i = (135040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135040
            case neg =>
              by_cases h : i.val < 135042
              case pos =>
                have hir : i = (135041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135041
              case neg =>
                have hir : i = (135042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135042
          case neg =>
            by_cases h : i.val < 135044
            case pos =>
              have hir : i = (135043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135043
            case neg =>
              by_cases h : i.val < 135045
              case pos =>
                have hir : i = (135044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135044
              case neg =>
                have hir : i = (135045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135045
        case neg =>
          by_cases h : i.val < 135049
          case pos =>
            by_cases h : i.val < 135047
            case pos =>
              have hir : i = (135046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135046
            case neg =>
              by_cases h : i.val < 135048
              case pos =>
                have hir : i = (135047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135047
              case neg =>
                have hir : i = (135048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135048
          case neg =>
            by_cases h : i.val < 135050
            case pos =>
              have hir : i = (135049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135049
            case neg =>
              by_cases h : i.val < 135051
              case pos =>
                have hir : i = (135050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135050
              case neg =>
                have hir : i = (135051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135051
      case neg =>
        by_cases h : i.val < 135058
        case pos =>
          by_cases h : i.val < 135055
          case pos =>
            by_cases h : i.val < 135053
            case pos =>
              have hir : i = (135052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135052
            case neg =>
              by_cases h : i.val < 135054
              case pos =>
                have hir : i = (135053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135053
              case neg =>
                have hir : i = (135054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135054
          case neg =>
            by_cases h : i.val < 135056
            case pos =>
              have hir : i = (135055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135055
            case neg =>
              by_cases h : i.val < 135057
              case pos =>
                have hir : i = (135056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135056
              case neg =>
                have hir : i = (135057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135057
        case neg =>
          by_cases h : i.val < 135061
          case pos =>
            by_cases h : i.val < 135059
            case pos =>
              have hir : i = (135058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135058
            case neg =>
              by_cases h : i.val < 135060
              case pos =>
                have hir : i = (135059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135059
              case neg =>
                have hir : i = (135060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135060
          case neg =>
            by_cases h : i.val < 135063
            case pos =>
              by_cases h : i.val < 135062
              case pos =>
                have hir : i = (135061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135061
              case neg =>
                have hir : i = (135062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135062
            case neg =>
              by_cases h : i.val < 135064
              case pos =>
                have hir : i = (135063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135063
              case neg =>
                have hir : i = (135064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135064
    case neg =>
      by_cases h : i.val < 135077
      case pos =>
        by_cases h : i.val < 135071
        case pos =>
          by_cases h : i.val < 135068
          case pos =>
            by_cases h : i.val < 135066
            case pos =>
              have hir : i = (135065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135065
            case neg =>
              by_cases h : i.val < 135067
              case pos =>
                have hir : i = (135066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135066
              case neg =>
                have hir : i = (135067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135067
          case neg =>
            by_cases h : i.val < 135069
            case pos =>
              have hir : i = (135068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135068
            case neg =>
              by_cases h : i.val < 135070
              case pos =>
                have hir : i = (135069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135069
              case neg =>
                have hir : i = (135070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135070
        case neg =>
          by_cases h : i.val < 135074
          case pos =>
            by_cases h : i.val < 135072
            case pos =>
              have hir : i = (135071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135071
            case neg =>
              by_cases h : i.val < 135073
              case pos =>
                have hir : i = (135072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135072
              case neg =>
                have hir : i = (135073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135073
          case neg =>
            by_cases h : i.val < 135075
            case pos =>
              have hir : i = (135074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135074
            case neg =>
              by_cases h : i.val < 135076
              case pos =>
                have hir : i = (135075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135075
              case neg =>
                have hir : i = (135076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135076
      case neg =>
        by_cases h : i.val < 135083
        case pos =>
          by_cases h : i.val < 135080
          case pos =>
            by_cases h : i.val < 135078
            case pos =>
              have hir : i = (135077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135077
            case neg =>
              by_cases h : i.val < 135079
              case pos =>
                have hir : i = (135078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135078
              case neg =>
                have hir : i = (135079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135079
          case neg =>
            by_cases h : i.val < 135081
            case pos =>
              have hir : i = (135080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135080
            case neg =>
              by_cases h : i.val < 135082
              case pos =>
                have hir : i = (135081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135081
              case neg =>
                have hir : i = (135082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135082
        case neg =>
          by_cases h : i.val < 135086
          case pos =>
            by_cases h : i.val < 135084
            case pos =>
              have hir : i = (135083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135083
            case neg =>
              by_cases h : i.val < 135085
              case pos =>
                have hir : i = (135084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135084
              case neg =>
                have hir : i = (135085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135085
          case neg =>
            by_cases h : i.val < 135088
            case pos =>
              by_cases h : i.val < 135087
              case pos =>
                have hir : i = (135086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135086
              case neg =>
                have hir : i = (135087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135087
            case neg =>
              by_cases h : i.val < 135089
              case pos =>
                have hir : i = (135088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135088
              case neg =>
                have hir : i = (135089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135089
  case neg =>
    by_cases h : i.val < 135115
    case pos =>
      by_cases h : i.val < 135102
      case pos =>
        by_cases h : i.val < 135096
        case pos =>
          by_cases h : i.val < 135093
          case pos =>
            by_cases h : i.val < 135091
            case pos =>
              have hir : i = (135090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135090
            case neg =>
              by_cases h : i.val < 135092
              case pos =>
                have hir : i = (135091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135091
              case neg =>
                have hir : i = (135092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135092
          case neg =>
            by_cases h : i.val < 135094
            case pos =>
              have hir : i = (135093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135093
            case neg =>
              by_cases h : i.val < 135095
              case pos =>
                have hir : i = (135094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135094
              case neg =>
                have hir : i = (135095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135095
        case neg =>
          by_cases h : i.val < 135099
          case pos =>
            by_cases h : i.val < 135097
            case pos =>
              have hir : i = (135096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135096
            case neg =>
              by_cases h : i.val < 135098
              case pos =>
                have hir : i = (135097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135097
              case neg =>
                have hir : i = (135098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135098
          case neg =>
            by_cases h : i.val < 135100
            case pos =>
              have hir : i = (135099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135099
            case neg =>
              by_cases h : i.val < 135101
              case pos =>
                have hir : i = (135100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135100
              case neg =>
                have hir : i = (135101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135101
      case neg =>
        by_cases h : i.val < 135108
        case pos =>
          by_cases h : i.val < 135105
          case pos =>
            by_cases h : i.val < 135103
            case pos =>
              have hir : i = (135102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135102
            case neg =>
              by_cases h : i.val < 135104
              case pos =>
                have hir : i = (135103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135103
              case neg =>
                have hir : i = (135104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135104
          case neg =>
            by_cases h : i.val < 135106
            case pos =>
              have hir : i = (135105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135105
            case neg =>
              by_cases h : i.val < 135107
              case pos =>
                have hir : i = (135106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135106
              case neg =>
                have hir : i = (135107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135107
        case neg =>
          by_cases h : i.val < 135111
          case pos =>
            by_cases h : i.val < 135109
            case pos =>
              have hir : i = (135108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135108
            case neg =>
              by_cases h : i.val < 135110
              case pos =>
                have hir : i = (135109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135109
              case neg =>
                have hir : i = (135110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135110
          case neg =>
            by_cases h : i.val < 135113
            case pos =>
              by_cases h : i.val < 135112
              case pos =>
                have hir : i = (135111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135111
              case neg =>
                have hir : i = (135112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135112
            case neg =>
              by_cases h : i.val < 135114
              case pos =>
                have hir : i = (135113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135113
              case neg =>
                have hir : i = (135114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135114
    case neg =>
      by_cases h : i.val < 135127
      case pos =>
        by_cases h : i.val < 135121
        case pos =>
          by_cases h : i.val < 135118
          case pos =>
            by_cases h : i.val < 135116
            case pos =>
              have hir : i = (135115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135115
            case neg =>
              by_cases h : i.val < 135117
              case pos =>
                have hir : i = (135116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135116
              case neg =>
                have hir : i = (135117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135117
          case neg =>
            by_cases h : i.val < 135119
            case pos =>
              have hir : i = (135118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135118
            case neg =>
              by_cases h : i.val < 135120
              case pos =>
                have hir : i = (135119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135119
              case neg =>
                have hir : i = (135120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135120
        case neg =>
          by_cases h : i.val < 135124
          case pos =>
            by_cases h : i.val < 135122
            case pos =>
              have hir : i = (135121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135121
            case neg =>
              by_cases h : i.val < 135123
              case pos =>
                have hir : i = (135122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135122
              case neg =>
                have hir : i = (135123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135123
          case neg =>
            by_cases h : i.val < 135125
            case pos =>
              have hir : i = (135124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135124
            case neg =>
              by_cases h : i.val < 135126
              case pos =>
                have hir : i = (135125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135125
              case neg =>
                have hir : i = (135126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135126
      case neg =>
        by_cases h : i.val < 135133
        case pos =>
          by_cases h : i.val < 135130
          case pos =>
            by_cases h : i.val < 135128
            case pos =>
              have hir : i = (135127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135127
            case neg =>
              by_cases h : i.val < 135129
              case pos =>
                have hir : i = (135128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135128
              case neg =>
                have hir : i = (135129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135129
          case neg =>
            by_cases h : i.val < 135131
            case pos =>
              have hir : i = (135130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135130
            case neg =>
              by_cases h : i.val < 135132
              case pos =>
                have hir : i = (135131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135131
              case neg =>
                have hir : i = (135132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135132
        case neg =>
          by_cases h : i.val < 135136
          case pos =>
            by_cases h : i.val < 135134
            case pos =>
              have hir : i = (135133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135133
            case neg =>
              by_cases h : i.val < 135135
              case pos =>
                have hir : i = (135134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135134
              case neg =>
                have hir : i = (135135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135135
          case neg =>
            by_cases h : i.val < 135138
            case pos =>
              by_cases h : i.val < 135137
              case pos =>
                have hir : i = (135136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135136
              case neg =>
                have hir : i = (135137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135137
            case neg =>
              by_cases h : i.val < 135139
              case pos =>
                have hir : i = (135138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135138
              case neg =>
                have hir : i = (135139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I014

/-- The complete scalar relation interval [135140,135240). -/
theorem I015 (i : Fin 149155) (hlo : 135140 ≤ i.val) (hhi : i.val < 135240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 135190
  case pos =>
    by_cases h : i.val < 135165
    case pos =>
      by_cases h : i.val < 135152
      case pos =>
        by_cases h : i.val < 135146
        case pos =>
          by_cases h : i.val < 135143
          case pos =>
            by_cases h : i.val < 135141
            case pos =>
              have hir : i = (135140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135140
            case neg =>
              by_cases h : i.val < 135142
              case pos =>
                have hir : i = (135141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135141
              case neg =>
                have hir : i = (135142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135142
          case neg =>
            by_cases h : i.val < 135144
            case pos =>
              have hir : i = (135143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135143
            case neg =>
              by_cases h : i.val < 135145
              case pos =>
                have hir : i = (135144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135144
              case neg =>
                have hir : i = (135145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135145
        case neg =>
          by_cases h : i.val < 135149
          case pos =>
            by_cases h : i.val < 135147
            case pos =>
              have hir : i = (135146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135146
            case neg =>
              by_cases h : i.val < 135148
              case pos =>
                have hir : i = (135147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135147
              case neg =>
                have hir : i = (135148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135148
          case neg =>
            by_cases h : i.val < 135150
            case pos =>
              have hir : i = (135149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135149
            case neg =>
              by_cases h : i.val < 135151
              case pos =>
                have hir : i = (135150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135150
              case neg =>
                have hir : i = (135151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135151
      case neg =>
        by_cases h : i.val < 135158
        case pos =>
          by_cases h : i.val < 135155
          case pos =>
            by_cases h : i.val < 135153
            case pos =>
              have hir : i = (135152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135152
            case neg =>
              by_cases h : i.val < 135154
              case pos =>
                have hir : i = (135153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135153
              case neg =>
                have hir : i = (135154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135154
          case neg =>
            by_cases h : i.val < 135156
            case pos =>
              have hir : i = (135155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135155
            case neg =>
              by_cases h : i.val < 135157
              case pos =>
                have hir : i = (135156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135156
              case neg =>
                have hir : i = (135157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135157
        case neg =>
          by_cases h : i.val < 135161
          case pos =>
            by_cases h : i.val < 135159
            case pos =>
              have hir : i = (135158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135158
            case neg =>
              by_cases h : i.val < 135160
              case pos =>
                have hir : i = (135159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135159
              case neg =>
                have hir : i = (135160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135160
          case neg =>
            by_cases h : i.val < 135163
            case pos =>
              by_cases h : i.val < 135162
              case pos =>
                have hir : i = (135161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135161
              case neg =>
                have hir : i = (135162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135162
            case neg =>
              by_cases h : i.val < 135164
              case pos =>
                have hir : i = (135163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135163
              case neg =>
                have hir : i = (135164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135164
    case neg =>
      by_cases h : i.val < 135177
      case pos =>
        by_cases h : i.val < 135171
        case pos =>
          by_cases h : i.val < 135168
          case pos =>
            by_cases h : i.val < 135166
            case pos =>
              have hir : i = (135165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135165
            case neg =>
              by_cases h : i.val < 135167
              case pos =>
                have hir : i = (135166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135166
              case neg =>
                have hir : i = (135167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135167
          case neg =>
            by_cases h : i.val < 135169
            case pos =>
              have hir : i = (135168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135168
            case neg =>
              by_cases h : i.val < 135170
              case pos =>
                have hir : i = (135169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135169
              case neg =>
                have hir : i = (135170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135170
        case neg =>
          by_cases h : i.val < 135174
          case pos =>
            by_cases h : i.val < 135172
            case pos =>
              have hir : i = (135171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135171
            case neg =>
              by_cases h : i.val < 135173
              case pos =>
                have hir : i = (135172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135172
              case neg =>
                have hir : i = (135173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135173
          case neg =>
            by_cases h : i.val < 135175
            case pos =>
              have hir : i = (135174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135174
            case neg =>
              by_cases h : i.val < 135176
              case pos =>
                have hir : i = (135175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135175
              case neg =>
                have hir : i = (135176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135176
      case neg =>
        by_cases h : i.val < 135183
        case pos =>
          by_cases h : i.val < 135180
          case pos =>
            by_cases h : i.val < 135178
            case pos =>
              have hir : i = (135177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135177
            case neg =>
              by_cases h : i.val < 135179
              case pos =>
                have hir : i = (135178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135178
              case neg =>
                have hir : i = (135179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135179
          case neg =>
            by_cases h : i.val < 135181
            case pos =>
              have hir : i = (135180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135180
            case neg =>
              by_cases h : i.val < 135182
              case pos =>
                have hir : i = (135181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135181
              case neg =>
                have hir : i = (135182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135182
        case neg =>
          by_cases h : i.val < 135186
          case pos =>
            by_cases h : i.val < 135184
            case pos =>
              have hir : i = (135183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135183
            case neg =>
              by_cases h : i.val < 135185
              case pos =>
                have hir : i = (135184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135184
              case neg =>
                have hir : i = (135185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135185
          case neg =>
            by_cases h : i.val < 135188
            case pos =>
              by_cases h : i.val < 135187
              case pos =>
                have hir : i = (135186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135186
              case neg =>
                have hir : i = (135187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135187
            case neg =>
              by_cases h : i.val < 135189
              case pos =>
                have hir : i = (135188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135188
              case neg =>
                have hir : i = (135189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135189
  case neg =>
    by_cases h : i.val < 135215
    case pos =>
      by_cases h : i.val < 135202
      case pos =>
        by_cases h : i.val < 135196
        case pos =>
          by_cases h : i.val < 135193
          case pos =>
            by_cases h : i.val < 135191
            case pos =>
              have hir : i = (135190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135190
            case neg =>
              by_cases h : i.val < 135192
              case pos =>
                have hir : i = (135191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135191
              case neg =>
                have hir : i = (135192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135192
          case neg =>
            by_cases h : i.val < 135194
            case pos =>
              have hir : i = (135193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135193
            case neg =>
              by_cases h : i.val < 135195
              case pos =>
                have hir : i = (135194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135194
              case neg =>
                have hir : i = (135195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135195
        case neg =>
          by_cases h : i.val < 135199
          case pos =>
            by_cases h : i.val < 135197
            case pos =>
              have hir : i = (135196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135196
            case neg =>
              by_cases h : i.val < 135198
              case pos =>
                have hir : i = (135197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135197
              case neg =>
                have hir : i = (135198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135198
          case neg =>
            by_cases h : i.val < 135200
            case pos =>
              have hir : i = (135199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135199
            case neg =>
              by_cases h : i.val < 135201
              case pos =>
                have hir : i = (135200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135200
              case neg =>
                have hir : i = (135201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135201
      case neg =>
        by_cases h : i.val < 135208
        case pos =>
          by_cases h : i.val < 135205
          case pos =>
            by_cases h : i.val < 135203
            case pos =>
              have hir : i = (135202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135202
            case neg =>
              by_cases h : i.val < 135204
              case pos =>
                have hir : i = (135203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135203
              case neg =>
                have hir : i = (135204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135204
          case neg =>
            by_cases h : i.val < 135206
            case pos =>
              have hir : i = (135205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135205
            case neg =>
              by_cases h : i.val < 135207
              case pos =>
                have hir : i = (135206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135206
              case neg =>
                have hir : i = (135207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135207
        case neg =>
          by_cases h : i.val < 135211
          case pos =>
            by_cases h : i.val < 135209
            case pos =>
              have hir : i = (135208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135208
            case neg =>
              by_cases h : i.val < 135210
              case pos =>
                have hir : i = (135209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135209
              case neg =>
                have hir : i = (135210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135210
          case neg =>
            by_cases h : i.val < 135213
            case pos =>
              by_cases h : i.val < 135212
              case pos =>
                have hir : i = (135211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135211
              case neg =>
                have hir : i = (135212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135212
            case neg =>
              by_cases h : i.val < 135214
              case pos =>
                have hir : i = (135213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135213
              case neg =>
                have hir : i = (135214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135214
    case neg =>
      by_cases h : i.val < 135227
      case pos =>
        by_cases h : i.val < 135221
        case pos =>
          by_cases h : i.val < 135218
          case pos =>
            by_cases h : i.val < 135216
            case pos =>
              have hir : i = (135215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135215
            case neg =>
              by_cases h : i.val < 135217
              case pos =>
                have hir : i = (135216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135216
              case neg =>
                have hir : i = (135217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135217
          case neg =>
            by_cases h : i.val < 135219
            case pos =>
              have hir : i = (135218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135218
            case neg =>
              by_cases h : i.val < 135220
              case pos =>
                have hir : i = (135219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135219
              case neg =>
                have hir : i = (135220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135220
        case neg =>
          by_cases h : i.val < 135224
          case pos =>
            by_cases h : i.val < 135222
            case pos =>
              have hir : i = (135221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135221
            case neg =>
              by_cases h : i.val < 135223
              case pos =>
                have hir : i = (135222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135222
              case neg =>
                have hir : i = (135223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135223
          case neg =>
            by_cases h : i.val < 135225
            case pos =>
              have hir : i = (135224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135224
            case neg =>
              by_cases h : i.val < 135226
              case pos =>
                have hir : i = (135225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135225
              case neg =>
                have hir : i = (135226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135226
      case neg =>
        by_cases h : i.val < 135233
        case pos =>
          by_cases h : i.val < 135230
          case pos =>
            by_cases h : i.val < 135228
            case pos =>
              have hir : i = (135227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135227
            case neg =>
              by_cases h : i.val < 135229
              case pos =>
                have hir : i = (135228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135228
              case neg =>
                have hir : i = (135229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135229
          case neg =>
            by_cases h : i.val < 135231
            case pos =>
              have hir : i = (135230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135230
            case neg =>
              by_cases h : i.val < 135232
              case pos =>
                have hir : i = (135231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135231
              case neg =>
                have hir : i = (135232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135232
        case neg =>
          by_cases h : i.val < 135236
          case pos =>
            by_cases h : i.val < 135234
            case pos =>
              have hir : i = (135233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135233
            case neg =>
              by_cases h : i.val < 135235
              case pos =>
                have hir : i = (135234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135234
              case neg =>
                have hir : i = (135235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135235
          case neg =>
            by_cases h : i.val < 135238
            case pos =>
              by_cases h : i.val < 135237
              case pos =>
                have hir : i = (135236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135236
              case neg =>
                have hir : i = (135237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135237
            case neg =>
              by_cases h : i.val < 135239
              case pos =>
                have hir : i = (135238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135238
              case neg =>
                have hir : i = (135239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I015

/-- The complete scalar relation interval [135240,135340). -/
theorem I016 (i : Fin 149155) (hlo : 135240 ≤ i.val) (hhi : i.val < 135340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 135290
  case pos =>
    by_cases h : i.val < 135265
    case pos =>
      by_cases h : i.val < 135252
      case pos =>
        by_cases h : i.val < 135246
        case pos =>
          by_cases h : i.val < 135243
          case pos =>
            by_cases h : i.val < 135241
            case pos =>
              have hir : i = (135240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135240
            case neg =>
              by_cases h : i.val < 135242
              case pos =>
                have hir : i = (135241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135241
              case neg =>
                have hir : i = (135242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135242
          case neg =>
            by_cases h : i.val < 135244
            case pos =>
              have hir : i = (135243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135243
            case neg =>
              by_cases h : i.val < 135245
              case pos =>
                have hir : i = (135244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135244
              case neg =>
                have hir : i = (135245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135245
        case neg =>
          by_cases h : i.val < 135249
          case pos =>
            by_cases h : i.val < 135247
            case pos =>
              have hir : i = (135246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135246
            case neg =>
              by_cases h : i.val < 135248
              case pos =>
                have hir : i = (135247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135247
              case neg =>
                have hir : i = (135248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135248
          case neg =>
            by_cases h : i.val < 135250
            case pos =>
              have hir : i = (135249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135249
            case neg =>
              by_cases h : i.val < 135251
              case pos =>
                have hir : i = (135250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135250
              case neg =>
                have hir : i = (135251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135251
      case neg =>
        by_cases h : i.val < 135258
        case pos =>
          by_cases h : i.val < 135255
          case pos =>
            by_cases h : i.val < 135253
            case pos =>
              have hir : i = (135252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135252
            case neg =>
              by_cases h : i.val < 135254
              case pos =>
                have hir : i = (135253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135253
              case neg =>
                have hir : i = (135254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135254
          case neg =>
            by_cases h : i.val < 135256
            case pos =>
              have hir : i = (135255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135255
            case neg =>
              by_cases h : i.val < 135257
              case pos =>
                have hir : i = (135256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135256
              case neg =>
                have hir : i = (135257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135257
        case neg =>
          by_cases h : i.val < 135261
          case pos =>
            by_cases h : i.val < 135259
            case pos =>
              have hir : i = (135258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135258
            case neg =>
              by_cases h : i.val < 135260
              case pos =>
                have hir : i = (135259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135259
              case neg =>
                have hir : i = (135260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135260
          case neg =>
            by_cases h : i.val < 135263
            case pos =>
              by_cases h : i.val < 135262
              case pos =>
                have hir : i = (135261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135261
              case neg =>
                have hir : i = (135262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135262
            case neg =>
              by_cases h : i.val < 135264
              case pos =>
                have hir : i = (135263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135263
              case neg =>
                have hir : i = (135264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135264
    case neg =>
      by_cases h : i.val < 135277
      case pos =>
        by_cases h : i.val < 135271
        case pos =>
          by_cases h : i.val < 135268
          case pos =>
            by_cases h : i.val < 135266
            case pos =>
              have hir : i = (135265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135265
            case neg =>
              by_cases h : i.val < 135267
              case pos =>
                have hir : i = (135266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135266
              case neg =>
                have hir : i = (135267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135267
          case neg =>
            by_cases h : i.val < 135269
            case pos =>
              have hir : i = (135268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135268
            case neg =>
              by_cases h : i.val < 135270
              case pos =>
                have hir : i = (135269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135269
              case neg =>
                have hir : i = (135270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135270
        case neg =>
          by_cases h : i.val < 135274
          case pos =>
            by_cases h : i.val < 135272
            case pos =>
              have hir : i = (135271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135271
            case neg =>
              by_cases h : i.val < 135273
              case pos =>
                have hir : i = (135272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135272
              case neg =>
                have hir : i = (135273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135273
          case neg =>
            by_cases h : i.val < 135275
            case pos =>
              have hir : i = (135274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135274
            case neg =>
              by_cases h : i.val < 135276
              case pos =>
                have hir : i = (135275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135275
              case neg =>
                have hir : i = (135276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135276
      case neg =>
        by_cases h : i.val < 135283
        case pos =>
          by_cases h : i.val < 135280
          case pos =>
            by_cases h : i.val < 135278
            case pos =>
              have hir : i = (135277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135277
            case neg =>
              by_cases h : i.val < 135279
              case pos =>
                have hir : i = (135278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135278
              case neg =>
                have hir : i = (135279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135279
          case neg =>
            by_cases h : i.val < 135281
            case pos =>
              have hir : i = (135280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135280
            case neg =>
              by_cases h : i.val < 135282
              case pos =>
                have hir : i = (135281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135281
              case neg =>
                have hir : i = (135282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135282
        case neg =>
          by_cases h : i.val < 135286
          case pos =>
            by_cases h : i.val < 135284
            case pos =>
              have hir : i = (135283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135283
            case neg =>
              by_cases h : i.val < 135285
              case pos =>
                have hir : i = (135284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135284
              case neg =>
                have hir : i = (135285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135285
          case neg =>
            by_cases h : i.val < 135288
            case pos =>
              by_cases h : i.val < 135287
              case pos =>
                have hir : i = (135286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135286
              case neg =>
                have hir : i = (135287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135287
            case neg =>
              by_cases h : i.val < 135289
              case pos =>
                have hir : i = (135288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135288
              case neg =>
                have hir : i = (135289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135289
  case neg =>
    by_cases h : i.val < 135315
    case pos =>
      by_cases h : i.val < 135302
      case pos =>
        by_cases h : i.val < 135296
        case pos =>
          by_cases h : i.val < 135293
          case pos =>
            by_cases h : i.val < 135291
            case pos =>
              have hir : i = (135290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135290
            case neg =>
              by_cases h : i.val < 135292
              case pos =>
                have hir : i = (135291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135291
              case neg =>
                have hir : i = (135292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135292
          case neg =>
            by_cases h : i.val < 135294
            case pos =>
              have hir : i = (135293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135293
            case neg =>
              by_cases h : i.val < 135295
              case pos =>
                have hir : i = (135294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135294
              case neg =>
                have hir : i = (135295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135295
        case neg =>
          by_cases h : i.val < 135299
          case pos =>
            by_cases h : i.val < 135297
            case pos =>
              have hir : i = (135296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135296
            case neg =>
              by_cases h : i.val < 135298
              case pos =>
                have hir : i = (135297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135297
              case neg =>
                have hir : i = (135298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135298
          case neg =>
            by_cases h : i.val < 135300
            case pos =>
              have hir : i = (135299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135299
            case neg =>
              by_cases h : i.val < 135301
              case pos =>
                have hir : i = (135300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135300
              case neg =>
                have hir : i = (135301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135301
      case neg =>
        by_cases h : i.val < 135308
        case pos =>
          by_cases h : i.val < 135305
          case pos =>
            by_cases h : i.val < 135303
            case pos =>
              have hir : i = (135302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135302
            case neg =>
              by_cases h : i.val < 135304
              case pos =>
                have hir : i = (135303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135303
              case neg =>
                have hir : i = (135304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135304
          case neg =>
            by_cases h : i.val < 135306
            case pos =>
              have hir : i = (135305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135305
            case neg =>
              by_cases h : i.val < 135307
              case pos =>
                have hir : i = (135306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135306
              case neg =>
                have hir : i = (135307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135307
        case neg =>
          by_cases h : i.val < 135311
          case pos =>
            by_cases h : i.val < 135309
            case pos =>
              have hir : i = (135308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135308
            case neg =>
              by_cases h : i.val < 135310
              case pos =>
                have hir : i = (135309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135309
              case neg =>
                have hir : i = (135310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135310
          case neg =>
            by_cases h : i.val < 135313
            case pos =>
              by_cases h : i.val < 135312
              case pos =>
                have hir : i = (135311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135311
              case neg =>
                have hir : i = (135312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135312
            case neg =>
              by_cases h : i.val < 135314
              case pos =>
                have hir : i = (135313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135313
              case neg =>
                have hir : i = (135314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135314
    case neg =>
      by_cases h : i.val < 135327
      case pos =>
        by_cases h : i.val < 135321
        case pos =>
          by_cases h : i.val < 135318
          case pos =>
            by_cases h : i.val < 135316
            case pos =>
              have hir : i = (135315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135315
            case neg =>
              by_cases h : i.val < 135317
              case pos =>
                have hir : i = (135316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135316
              case neg =>
                have hir : i = (135317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135317
          case neg =>
            by_cases h : i.val < 135319
            case pos =>
              have hir : i = (135318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135318
            case neg =>
              by_cases h : i.val < 135320
              case pos =>
                have hir : i = (135319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135319
              case neg =>
                have hir : i = (135320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135320
        case neg =>
          by_cases h : i.val < 135324
          case pos =>
            by_cases h : i.val < 135322
            case pos =>
              have hir : i = (135321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135321
            case neg =>
              by_cases h : i.val < 135323
              case pos =>
                have hir : i = (135322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135322
              case neg =>
                have hir : i = (135323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135323
          case neg =>
            by_cases h : i.val < 135325
            case pos =>
              have hir : i = (135324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135324
            case neg =>
              by_cases h : i.val < 135326
              case pos =>
                have hir : i = (135325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135325
              case neg =>
                have hir : i = (135326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135326
      case neg =>
        by_cases h : i.val < 135333
        case pos =>
          by_cases h : i.val < 135330
          case pos =>
            by_cases h : i.val < 135328
            case pos =>
              have hir : i = (135327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135327
            case neg =>
              by_cases h : i.val < 135329
              case pos =>
                have hir : i = (135328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135328
              case neg =>
                have hir : i = (135329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135329
          case neg =>
            by_cases h : i.val < 135331
            case pos =>
              have hir : i = (135330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135330
            case neg =>
              by_cases h : i.val < 135332
              case pos =>
                have hir : i = (135331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135331
              case neg =>
                have hir : i = (135332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135332
        case neg =>
          by_cases h : i.val < 135336
          case pos =>
            by_cases h : i.val < 135334
            case pos =>
              have hir : i = (135333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135333
            case neg =>
              by_cases h : i.val < 135335
              case pos =>
                have hir : i = (135334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135334
              case neg =>
                have hir : i = (135335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135335
          case neg =>
            by_cases h : i.val < 135338
            case pos =>
              by_cases h : i.val < 135337
              case pos =>
                have hir : i = (135336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135336
              case neg =>
                have hir : i = (135337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135337
            case neg =>
              by_cases h : i.val < 135339
              case pos =>
                have hir : i = (135338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135338
              case neg =>
                have hir : i = (135339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I016

/-- The complete scalar relation interval [135340,135440). -/
theorem I017 (i : Fin 149155) (hlo : 135340 ≤ i.val) (hhi : i.val < 135440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 135390
  case pos =>
    by_cases h : i.val < 135365
    case pos =>
      by_cases h : i.val < 135352
      case pos =>
        by_cases h : i.val < 135346
        case pos =>
          by_cases h : i.val < 135343
          case pos =>
            by_cases h : i.val < 135341
            case pos =>
              have hir : i = (135340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135340
            case neg =>
              by_cases h : i.val < 135342
              case pos =>
                have hir : i = (135341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135341
              case neg =>
                have hir : i = (135342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135342
          case neg =>
            by_cases h : i.val < 135344
            case pos =>
              have hir : i = (135343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135343
            case neg =>
              by_cases h : i.val < 135345
              case pos =>
                have hir : i = (135344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135344
              case neg =>
                have hir : i = (135345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135345
        case neg =>
          by_cases h : i.val < 135349
          case pos =>
            by_cases h : i.val < 135347
            case pos =>
              have hir : i = (135346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135346
            case neg =>
              by_cases h : i.val < 135348
              case pos =>
                have hir : i = (135347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135347
              case neg =>
                have hir : i = (135348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135348
          case neg =>
            by_cases h : i.val < 135350
            case pos =>
              have hir : i = (135349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135349
            case neg =>
              by_cases h : i.val < 135351
              case pos =>
                have hir : i = (135350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135350
              case neg =>
                have hir : i = (135351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135351
      case neg =>
        by_cases h : i.val < 135358
        case pos =>
          by_cases h : i.val < 135355
          case pos =>
            by_cases h : i.val < 135353
            case pos =>
              have hir : i = (135352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135352
            case neg =>
              by_cases h : i.val < 135354
              case pos =>
                have hir : i = (135353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135353
              case neg =>
                have hir : i = (135354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135354
          case neg =>
            by_cases h : i.val < 135356
            case pos =>
              have hir : i = (135355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135355
            case neg =>
              by_cases h : i.val < 135357
              case pos =>
                have hir : i = (135356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135356
              case neg =>
                have hir : i = (135357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135357
        case neg =>
          by_cases h : i.val < 135361
          case pos =>
            by_cases h : i.val < 135359
            case pos =>
              have hir : i = (135358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135358
            case neg =>
              by_cases h : i.val < 135360
              case pos =>
                have hir : i = (135359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135359
              case neg =>
                have hir : i = (135360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135360
          case neg =>
            by_cases h : i.val < 135363
            case pos =>
              by_cases h : i.val < 135362
              case pos =>
                have hir : i = (135361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135361
              case neg =>
                have hir : i = (135362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135362
            case neg =>
              by_cases h : i.val < 135364
              case pos =>
                have hir : i = (135363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135363
              case neg =>
                have hir : i = (135364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135364
    case neg =>
      by_cases h : i.val < 135377
      case pos =>
        by_cases h : i.val < 135371
        case pos =>
          by_cases h : i.val < 135368
          case pos =>
            by_cases h : i.val < 135366
            case pos =>
              have hir : i = (135365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135365
            case neg =>
              by_cases h : i.val < 135367
              case pos =>
                have hir : i = (135366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135366
              case neg =>
                have hir : i = (135367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135367
          case neg =>
            by_cases h : i.val < 135369
            case pos =>
              have hir : i = (135368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135368
            case neg =>
              by_cases h : i.val < 135370
              case pos =>
                have hir : i = (135369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135369
              case neg =>
                have hir : i = (135370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135370
        case neg =>
          by_cases h : i.val < 135374
          case pos =>
            by_cases h : i.val < 135372
            case pos =>
              have hir : i = (135371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135371
            case neg =>
              by_cases h : i.val < 135373
              case pos =>
                have hir : i = (135372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135372
              case neg =>
                have hir : i = (135373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135373
          case neg =>
            by_cases h : i.val < 135375
            case pos =>
              have hir : i = (135374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135374
            case neg =>
              by_cases h : i.val < 135376
              case pos =>
                have hir : i = (135375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135375
              case neg =>
                have hir : i = (135376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135376
      case neg =>
        by_cases h : i.val < 135383
        case pos =>
          by_cases h : i.val < 135380
          case pos =>
            by_cases h : i.val < 135378
            case pos =>
              have hir : i = (135377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135377
            case neg =>
              by_cases h : i.val < 135379
              case pos =>
                have hir : i = (135378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135378
              case neg =>
                have hir : i = (135379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135379
          case neg =>
            by_cases h : i.val < 135381
            case pos =>
              have hir : i = (135380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135380
            case neg =>
              by_cases h : i.val < 135382
              case pos =>
                have hir : i = (135381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135381
              case neg =>
                have hir : i = (135382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135382
        case neg =>
          by_cases h : i.val < 135386
          case pos =>
            by_cases h : i.val < 135384
            case pos =>
              have hir : i = (135383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135383
            case neg =>
              by_cases h : i.val < 135385
              case pos =>
                have hir : i = (135384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135384
              case neg =>
                have hir : i = (135385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135385
          case neg =>
            by_cases h : i.val < 135388
            case pos =>
              by_cases h : i.val < 135387
              case pos =>
                have hir : i = (135386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135386
              case neg =>
                have hir : i = (135387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135387
            case neg =>
              by_cases h : i.val < 135389
              case pos =>
                have hir : i = (135388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135388
              case neg =>
                have hir : i = (135389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135389
  case neg =>
    by_cases h : i.val < 135415
    case pos =>
      by_cases h : i.val < 135402
      case pos =>
        by_cases h : i.val < 135396
        case pos =>
          by_cases h : i.val < 135393
          case pos =>
            by_cases h : i.val < 135391
            case pos =>
              have hir : i = (135390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135390
            case neg =>
              by_cases h : i.val < 135392
              case pos =>
                have hir : i = (135391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135391
              case neg =>
                have hir : i = (135392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135392
          case neg =>
            by_cases h : i.val < 135394
            case pos =>
              have hir : i = (135393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135393
            case neg =>
              by_cases h : i.val < 135395
              case pos =>
                have hir : i = (135394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135394
              case neg =>
                have hir : i = (135395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135395
        case neg =>
          by_cases h : i.val < 135399
          case pos =>
            by_cases h : i.val < 135397
            case pos =>
              have hir : i = (135396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135396
            case neg =>
              by_cases h : i.val < 135398
              case pos =>
                have hir : i = (135397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135397
              case neg =>
                have hir : i = (135398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135398
          case neg =>
            by_cases h : i.val < 135400
            case pos =>
              have hir : i = (135399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135399
            case neg =>
              by_cases h : i.val < 135401
              case pos =>
                have hir : i = (135400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135400
              case neg =>
                have hir : i = (135401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135401
      case neg =>
        by_cases h : i.val < 135408
        case pos =>
          by_cases h : i.val < 135405
          case pos =>
            by_cases h : i.val < 135403
            case pos =>
              have hir : i = (135402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135402
            case neg =>
              by_cases h : i.val < 135404
              case pos =>
                have hir : i = (135403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135403
              case neg =>
                have hir : i = (135404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135404
          case neg =>
            by_cases h : i.val < 135406
            case pos =>
              have hir : i = (135405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135405
            case neg =>
              by_cases h : i.val < 135407
              case pos =>
                have hir : i = (135406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135406
              case neg =>
                have hir : i = (135407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135407
        case neg =>
          by_cases h : i.val < 135411
          case pos =>
            by_cases h : i.val < 135409
            case pos =>
              have hir : i = (135408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135408
            case neg =>
              by_cases h : i.val < 135410
              case pos =>
                have hir : i = (135409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135409
              case neg =>
                have hir : i = (135410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135410
          case neg =>
            by_cases h : i.val < 135413
            case pos =>
              by_cases h : i.val < 135412
              case pos =>
                have hir : i = (135411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135411
              case neg =>
                have hir : i = (135412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135412
            case neg =>
              by_cases h : i.val < 135414
              case pos =>
                have hir : i = (135413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135413
              case neg =>
                have hir : i = (135414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135414
    case neg =>
      by_cases h : i.val < 135427
      case pos =>
        by_cases h : i.val < 135421
        case pos =>
          by_cases h : i.val < 135418
          case pos =>
            by_cases h : i.val < 135416
            case pos =>
              have hir : i = (135415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135415
            case neg =>
              by_cases h : i.val < 135417
              case pos =>
                have hir : i = (135416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135416
              case neg =>
                have hir : i = (135417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135417
          case neg =>
            by_cases h : i.val < 135419
            case pos =>
              have hir : i = (135418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135418
            case neg =>
              by_cases h : i.val < 135420
              case pos =>
                have hir : i = (135419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135419
              case neg =>
                have hir : i = (135420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135420
        case neg =>
          by_cases h : i.val < 135424
          case pos =>
            by_cases h : i.val < 135422
            case pos =>
              have hir : i = (135421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135421
            case neg =>
              by_cases h : i.val < 135423
              case pos =>
                have hir : i = (135422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135422
              case neg =>
                have hir : i = (135423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135423
          case neg =>
            by_cases h : i.val < 135425
            case pos =>
              have hir : i = (135424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135424
            case neg =>
              by_cases h : i.val < 135426
              case pos =>
                have hir : i = (135425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135425
              case neg =>
                have hir : i = (135426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135426
      case neg =>
        by_cases h : i.val < 135433
        case pos =>
          by_cases h : i.val < 135430
          case pos =>
            by_cases h : i.val < 135428
            case pos =>
              have hir : i = (135427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135427
            case neg =>
              by_cases h : i.val < 135429
              case pos =>
                have hir : i = (135428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135428
              case neg =>
                have hir : i = (135429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135429
          case neg =>
            by_cases h : i.val < 135431
            case pos =>
              have hir : i = (135430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135430
            case neg =>
              by_cases h : i.val < 135432
              case pos =>
                have hir : i = (135431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135431
              case neg =>
                have hir : i = (135432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135432
        case neg =>
          by_cases h : i.val < 135436
          case pos =>
            by_cases h : i.val < 135434
            case pos =>
              have hir : i = (135433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135433
            case neg =>
              by_cases h : i.val < 135435
              case pos =>
                have hir : i = (135434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135434
              case neg =>
                have hir : i = (135435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135435
          case neg =>
            by_cases h : i.val < 135438
            case pos =>
              by_cases h : i.val < 135437
              case pos =>
                have hir : i = (135436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135436
              case neg =>
                have hir : i = (135437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135437
            case neg =>
              by_cases h : i.val < 135439
              case pos =>
                have hir : i = (135438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135438
              case neg =>
                have hir : i = (135439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I017

/-- The complete scalar relation interval [135440,135540). -/
theorem I018 (i : Fin 149155) (hlo : 135440 ≤ i.val) (hhi : i.val < 135540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 135490
  case pos =>
    by_cases h : i.val < 135465
    case pos =>
      by_cases h : i.val < 135452
      case pos =>
        by_cases h : i.val < 135446
        case pos =>
          by_cases h : i.val < 135443
          case pos =>
            by_cases h : i.val < 135441
            case pos =>
              have hir : i = (135440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135440
            case neg =>
              by_cases h : i.val < 135442
              case pos =>
                have hir : i = (135441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135441
              case neg =>
                have hir : i = (135442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135442
          case neg =>
            by_cases h : i.val < 135444
            case pos =>
              have hir : i = (135443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135443
            case neg =>
              by_cases h : i.val < 135445
              case pos =>
                have hir : i = (135444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135444
              case neg =>
                have hir : i = (135445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135445
        case neg =>
          by_cases h : i.val < 135449
          case pos =>
            by_cases h : i.val < 135447
            case pos =>
              have hir : i = (135446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135446
            case neg =>
              by_cases h : i.val < 135448
              case pos =>
                have hir : i = (135447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135447
              case neg =>
                have hir : i = (135448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135448
          case neg =>
            by_cases h : i.val < 135450
            case pos =>
              have hir : i = (135449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135449
            case neg =>
              by_cases h : i.val < 135451
              case pos =>
                have hir : i = (135450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135450
              case neg =>
                have hir : i = (135451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135451
      case neg =>
        by_cases h : i.val < 135458
        case pos =>
          by_cases h : i.val < 135455
          case pos =>
            by_cases h : i.val < 135453
            case pos =>
              have hir : i = (135452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135452
            case neg =>
              by_cases h : i.val < 135454
              case pos =>
                have hir : i = (135453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135453
              case neg =>
                have hir : i = (135454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135454
          case neg =>
            by_cases h : i.val < 135456
            case pos =>
              have hir : i = (135455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135455
            case neg =>
              by_cases h : i.val < 135457
              case pos =>
                have hir : i = (135456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135456
              case neg =>
                have hir : i = (135457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135457
        case neg =>
          by_cases h : i.val < 135461
          case pos =>
            by_cases h : i.val < 135459
            case pos =>
              have hir : i = (135458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135458
            case neg =>
              by_cases h : i.val < 135460
              case pos =>
                have hir : i = (135459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135459
              case neg =>
                have hir : i = (135460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135460
          case neg =>
            by_cases h : i.val < 135463
            case pos =>
              by_cases h : i.val < 135462
              case pos =>
                have hir : i = (135461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135461
              case neg =>
                have hir : i = (135462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135462
            case neg =>
              by_cases h : i.val < 135464
              case pos =>
                have hir : i = (135463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135463
              case neg =>
                have hir : i = (135464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135464
    case neg =>
      by_cases h : i.val < 135477
      case pos =>
        by_cases h : i.val < 135471
        case pos =>
          by_cases h : i.val < 135468
          case pos =>
            by_cases h : i.val < 135466
            case pos =>
              have hir : i = (135465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135465
            case neg =>
              by_cases h : i.val < 135467
              case pos =>
                have hir : i = (135466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135466
              case neg =>
                have hir : i = (135467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135467
          case neg =>
            by_cases h : i.val < 135469
            case pos =>
              have hir : i = (135468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135468
            case neg =>
              by_cases h : i.val < 135470
              case pos =>
                have hir : i = (135469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135469
              case neg =>
                have hir : i = (135470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135470
        case neg =>
          by_cases h : i.val < 135474
          case pos =>
            by_cases h : i.val < 135472
            case pos =>
              have hir : i = (135471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135471
            case neg =>
              by_cases h : i.val < 135473
              case pos =>
                have hir : i = (135472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135472
              case neg =>
                have hir : i = (135473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135473
          case neg =>
            by_cases h : i.val < 135475
            case pos =>
              have hir : i = (135474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135474
            case neg =>
              by_cases h : i.val < 135476
              case pos =>
                have hir : i = (135475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135475
              case neg =>
                have hir : i = (135476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135476
      case neg =>
        by_cases h : i.val < 135483
        case pos =>
          by_cases h : i.val < 135480
          case pos =>
            by_cases h : i.val < 135478
            case pos =>
              have hir : i = (135477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135477
            case neg =>
              by_cases h : i.val < 135479
              case pos =>
                have hir : i = (135478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135478
              case neg =>
                have hir : i = (135479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135479
          case neg =>
            by_cases h : i.val < 135481
            case pos =>
              have hir : i = (135480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135480
            case neg =>
              by_cases h : i.val < 135482
              case pos =>
                have hir : i = (135481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135481
              case neg =>
                have hir : i = (135482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135482
        case neg =>
          by_cases h : i.val < 135486
          case pos =>
            by_cases h : i.val < 135484
            case pos =>
              have hir : i = (135483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135483
            case neg =>
              by_cases h : i.val < 135485
              case pos =>
                have hir : i = (135484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135484
              case neg =>
                have hir : i = (135485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135485
          case neg =>
            by_cases h : i.val < 135488
            case pos =>
              by_cases h : i.val < 135487
              case pos =>
                have hir : i = (135486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135486
              case neg =>
                have hir : i = (135487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135487
            case neg =>
              by_cases h : i.val < 135489
              case pos =>
                have hir : i = (135488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135488
              case neg =>
                have hir : i = (135489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135489
  case neg =>
    by_cases h : i.val < 135515
    case pos =>
      by_cases h : i.val < 135502
      case pos =>
        by_cases h : i.val < 135496
        case pos =>
          by_cases h : i.val < 135493
          case pos =>
            by_cases h : i.val < 135491
            case pos =>
              have hir : i = (135490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135490
            case neg =>
              by_cases h : i.val < 135492
              case pos =>
                have hir : i = (135491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135491
              case neg =>
                have hir : i = (135492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135492
          case neg =>
            by_cases h : i.val < 135494
            case pos =>
              have hir : i = (135493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135493
            case neg =>
              by_cases h : i.val < 135495
              case pos =>
                have hir : i = (135494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135494
              case neg =>
                have hir : i = (135495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135495
        case neg =>
          by_cases h : i.val < 135499
          case pos =>
            by_cases h : i.val < 135497
            case pos =>
              have hir : i = (135496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135496
            case neg =>
              by_cases h : i.val < 135498
              case pos =>
                have hir : i = (135497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135497
              case neg =>
                have hir : i = (135498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135498
          case neg =>
            by_cases h : i.val < 135500
            case pos =>
              have hir : i = (135499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135499
            case neg =>
              by_cases h : i.val < 135501
              case pos =>
                have hir : i = (135500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135500
              case neg =>
                have hir : i = (135501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135501
      case neg =>
        by_cases h : i.val < 135508
        case pos =>
          by_cases h : i.val < 135505
          case pos =>
            by_cases h : i.val < 135503
            case pos =>
              have hir : i = (135502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135502
            case neg =>
              by_cases h : i.val < 135504
              case pos =>
                have hir : i = (135503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135503
              case neg =>
                have hir : i = (135504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135504
          case neg =>
            by_cases h : i.val < 135506
            case pos =>
              have hir : i = (135505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135505
            case neg =>
              by_cases h : i.val < 135507
              case pos =>
                have hir : i = (135506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135506
              case neg =>
                have hir : i = (135507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135507
        case neg =>
          by_cases h : i.val < 135511
          case pos =>
            by_cases h : i.val < 135509
            case pos =>
              have hir : i = (135508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135508
            case neg =>
              by_cases h : i.val < 135510
              case pos =>
                have hir : i = (135509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135509
              case neg =>
                have hir : i = (135510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135510
          case neg =>
            by_cases h : i.val < 135513
            case pos =>
              by_cases h : i.val < 135512
              case pos =>
                have hir : i = (135511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135511
              case neg =>
                have hir : i = (135512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135512
            case neg =>
              by_cases h : i.val < 135514
              case pos =>
                have hir : i = (135513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135513
              case neg =>
                have hir : i = (135514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135514
    case neg =>
      by_cases h : i.val < 135527
      case pos =>
        by_cases h : i.val < 135521
        case pos =>
          by_cases h : i.val < 135518
          case pos =>
            by_cases h : i.val < 135516
            case pos =>
              have hir : i = (135515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135515
            case neg =>
              by_cases h : i.val < 135517
              case pos =>
                have hir : i = (135516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135516
              case neg =>
                have hir : i = (135517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135517
          case neg =>
            by_cases h : i.val < 135519
            case pos =>
              have hir : i = (135518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135518
            case neg =>
              by_cases h : i.val < 135520
              case pos =>
                have hir : i = (135519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135519
              case neg =>
                have hir : i = (135520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135520
        case neg =>
          by_cases h : i.val < 135524
          case pos =>
            by_cases h : i.val < 135522
            case pos =>
              have hir : i = (135521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135521
            case neg =>
              by_cases h : i.val < 135523
              case pos =>
                have hir : i = (135522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135522
              case neg =>
                have hir : i = (135523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135523
          case neg =>
            by_cases h : i.val < 135525
            case pos =>
              have hir : i = (135524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135524
            case neg =>
              by_cases h : i.val < 135526
              case pos =>
                have hir : i = (135525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135525
              case neg =>
                have hir : i = (135526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135526
      case neg =>
        by_cases h : i.val < 135533
        case pos =>
          by_cases h : i.val < 135530
          case pos =>
            by_cases h : i.val < 135528
            case pos =>
              have hir : i = (135527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135527
            case neg =>
              by_cases h : i.val < 135529
              case pos =>
                have hir : i = (135528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135528
              case neg =>
                have hir : i = (135529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135529
          case neg =>
            by_cases h : i.val < 135531
            case pos =>
              have hir : i = (135530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135530
            case neg =>
              by_cases h : i.val < 135532
              case pos =>
                have hir : i = (135531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135531
              case neg =>
                have hir : i = (135532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135532
        case neg =>
          by_cases h : i.val < 135536
          case pos =>
            by_cases h : i.val < 135534
            case pos =>
              have hir : i = (135533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135533
            case neg =>
              by_cases h : i.val < 135535
              case pos =>
                have hir : i = (135534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135534
              case neg =>
                have hir : i = (135535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135535
          case neg =>
            by_cases h : i.val < 135538
            case pos =>
              by_cases h : i.val < 135537
              case pos =>
                have hir : i = (135536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135536
              case neg =>
                have hir : i = (135537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135537
            case neg =>
              by_cases h : i.val < 135539
              case pos =>
                have hir : i = (135538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135538
              case neg =>
                have hir : i = (135539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I018

/-- The complete scalar relation interval [135540,135640). -/
theorem I019 (i : Fin 149155) (hlo : 135540 ≤ i.val) (hhi : i.val < 135640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 135590
  case pos =>
    by_cases h : i.val < 135565
    case pos =>
      by_cases h : i.val < 135552
      case pos =>
        by_cases h : i.val < 135546
        case pos =>
          by_cases h : i.val < 135543
          case pos =>
            by_cases h : i.val < 135541
            case pos =>
              have hir : i = (135540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135540
            case neg =>
              by_cases h : i.val < 135542
              case pos =>
                have hir : i = (135541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135541
              case neg =>
                have hir : i = (135542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135542
          case neg =>
            by_cases h : i.val < 135544
            case pos =>
              have hir : i = (135543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135543
            case neg =>
              by_cases h : i.val < 135545
              case pos =>
                have hir : i = (135544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135544
              case neg =>
                have hir : i = (135545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135545
        case neg =>
          by_cases h : i.val < 135549
          case pos =>
            by_cases h : i.val < 135547
            case pos =>
              have hir : i = (135546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135546
            case neg =>
              by_cases h : i.val < 135548
              case pos =>
                have hir : i = (135547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135547
              case neg =>
                have hir : i = (135548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135548
          case neg =>
            by_cases h : i.val < 135550
            case pos =>
              have hir : i = (135549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135549
            case neg =>
              by_cases h : i.val < 135551
              case pos =>
                have hir : i = (135550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135550
              case neg =>
                have hir : i = (135551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135551
      case neg =>
        by_cases h : i.val < 135558
        case pos =>
          by_cases h : i.val < 135555
          case pos =>
            by_cases h : i.val < 135553
            case pos =>
              have hir : i = (135552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135552
            case neg =>
              by_cases h : i.val < 135554
              case pos =>
                have hir : i = (135553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135553
              case neg =>
                have hir : i = (135554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135554
          case neg =>
            by_cases h : i.val < 135556
            case pos =>
              have hir : i = (135555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135555
            case neg =>
              by_cases h : i.val < 135557
              case pos =>
                have hir : i = (135556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135556
              case neg =>
                have hir : i = (135557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135557
        case neg =>
          by_cases h : i.val < 135561
          case pos =>
            by_cases h : i.val < 135559
            case pos =>
              have hir : i = (135558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135558
            case neg =>
              by_cases h : i.val < 135560
              case pos =>
                have hir : i = (135559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135559
              case neg =>
                have hir : i = (135560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135560
          case neg =>
            by_cases h : i.val < 135563
            case pos =>
              by_cases h : i.val < 135562
              case pos =>
                have hir : i = (135561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135561
              case neg =>
                have hir : i = (135562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135562
            case neg =>
              by_cases h : i.val < 135564
              case pos =>
                have hir : i = (135563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135563
              case neg =>
                have hir : i = (135564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135564
    case neg =>
      by_cases h : i.val < 135577
      case pos =>
        by_cases h : i.val < 135571
        case pos =>
          by_cases h : i.val < 135568
          case pos =>
            by_cases h : i.val < 135566
            case pos =>
              have hir : i = (135565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135565
            case neg =>
              by_cases h : i.val < 135567
              case pos =>
                have hir : i = (135566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135566
              case neg =>
                have hir : i = (135567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135567
          case neg =>
            by_cases h : i.val < 135569
            case pos =>
              have hir : i = (135568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135568
            case neg =>
              by_cases h : i.val < 135570
              case pos =>
                have hir : i = (135569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135569
              case neg =>
                have hir : i = (135570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135570
        case neg =>
          by_cases h : i.val < 135574
          case pos =>
            by_cases h : i.val < 135572
            case pos =>
              have hir : i = (135571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135571
            case neg =>
              by_cases h : i.val < 135573
              case pos =>
                have hir : i = (135572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135572
              case neg =>
                have hir : i = (135573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135573
          case neg =>
            by_cases h : i.val < 135575
            case pos =>
              have hir : i = (135574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135574
            case neg =>
              by_cases h : i.val < 135576
              case pos =>
                have hir : i = (135575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135575
              case neg =>
                have hir : i = (135576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135576
      case neg =>
        by_cases h : i.val < 135583
        case pos =>
          by_cases h : i.val < 135580
          case pos =>
            by_cases h : i.val < 135578
            case pos =>
              have hir : i = (135577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135577
            case neg =>
              by_cases h : i.val < 135579
              case pos =>
                have hir : i = (135578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135578
              case neg =>
                have hir : i = (135579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135579
          case neg =>
            by_cases h : i.val < 135581
            case pos =>
              have hir : i = (135580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135580
            case neg =>
              by_cases h : i.val < 135582
              case pos =>
                have hir : i = (135581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135581
              case neg =>
                have hir : i = (135582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135582
        case neg =>
          by_cases h : i.val < 135586
          case pos =>
            by_cases h : i.val < 135584
            case pos =>
              have hir : i = (135583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135583
            case neg =>
              by_cases h : i.val < 135585
              case pos =>
                have hir : i = (135584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135584
              case neg =>
                have hir : i = (135585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135585
          case neg =>
            by_cases h : i.val < 135588
            case pos =>
              by_cases h : i.val < 135587
              case pos =>
                have hir : i = (135586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135586
              case neg =>
                have hir : i = (135587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135587
            case neg =>
              by_cases h : i.val < 135589
              case pos =>
                have hir : i = (135588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135588
              case neg =>
                have hir : i = (135589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135589
  case neg =>
    by_cases h : i.val < 135615
    case pos =>
      by_cases h : i.val < 135602
      case pos =>
        by_cases h : i.val < 135596
        case pos =>
          by_cases h : i.val < 135593
          case pos =>
            by_cases h : i.val < 135591
            case pos =>
              have hir : i = (135590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135590
            case neg =>
              by_cases h : i.val < 135592
              case pos =>
                have hir : i = (135591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135591
              case neg =>
                have hir : i = (135592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135592
          case neg =>
            by_cases h : i.val < 135594
            case pos =>
              have hir : i = (135593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135593
            case neg =>
              by_cases h : i.val < 135595
              case pos =>
                have hir : i = (135594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135594
              case neg =>
                have hir : i = (135595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135595
        case neg =>
          by_cases h : i.val < 135599
          case pos =>
            by_cases h : i.val < 135597
            case pos =>
              have hir : i = (135596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135596
            case neg =>
              by_cases h : i.val < 135598
              case pos =>
                have hir : i = (135597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135597
              case neg =>
                have hir : i = (135598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135598
          case neg =>
            by_cases h : i.val < 135600
            case pos =>
              have hir : i = (135599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135599
            case neg =>
              by_cases h : i.val < 135601
              case pos =>
                have hir : i = (135600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135600
              case neg =>
                have hir : i = (135601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135601
      case neg =>
        by_cases h : i.val < 135608
        case pos =>
          by_cases h : i.val < 135605
          case pos =>
            by_cases h : i.val < 135603
            case pos =>
              have hir : i = (135602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135602
            case neg =>
              by_cases h : i.val < 135604
              case pos =>
                have hir : i = (135603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135603
              case neg =>
                have hir : i = (135604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135604
          case neg =>
            by_cases h : i.val < 135606
            case pos =>
              have hir : i = (135605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135605
            case neg =>
              by_cases h : i.val < 135607
              case pos =>
                have hir : i = (135606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135606
              case neg =>
                have hir : i = (135607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135607
        case neg =>
          by_cases h : i.val < 135611
          case pos =>
            by_cases h : i.val < 135609
            case pos =>
              have hir : i = (135608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135608
            case neg =>
              by_cases h : i.val < 135610
              case pos =>
                have hir : i = (135609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135609
              case neg =>
                have hir : i = (135610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135610
          case neg =>
            by_cases h : i.val < 135613
            case pos =>
              by_cases h : i.val < 135612
              case pos =>
                have hir : i = (135611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135611
              case neg =>
                have hir : i = (135612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135612
            case neg =>
              by_cases h : i.val < 135614
              case pos =>
                have hir : i = (135613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135613
              case neg =>
                have hir : i = (135614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135614
    case neg =>
      by_cases h : i.val < 135627
      case pos =>
        by_cases h : i.val < 135621
        case pos =>
          by_cases h : i.val < 135618
          case pos =>
            by_cases h : i.val < 135616
            case pos =>
              have hir : i = (135615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135615
            case neg =>
              by_cases h : i.val < 135617
              case pos =>
                have hir : i = (135616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135616
              case neg =>
                have hir : i = (135617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135617
          case neg =>
            by_cases h : i.val < 135619
            case pos =>
              have hir : i = (135618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135618
            case neg =>
              by_cases h : i.val < 135620
              case pos =>
                have hir : i = (135619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135619
              case neg =>
                have hir : i = (135620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135620
        case neg =>
          by_cases h : i.val < 135624
          case pos =>
            by_cases h : i.val < 135622
            case pos =>
              have hir : i = (135621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135621
            case neg =>
              by_cases h : i.val < 135623
              case pos =>
                have hir : i = (135622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135622
              case neg =>
                have hir : i = (135623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135623
          case neg =>
            by_cases h : i.val < 135625
            case pos =>
              have hir : i = (135624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135624
            case neg =>
              by_cases h : i.val < 135626
              case pos =>
                have hir : i = (135625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135625
              case neg =>
                have hir : i = (135626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135626
      case neg =>
        by_cases h : i.val < 135633
        case pos =>
          by_cases h : i.val < 135630
          case pos =>
            by_cases h : i.val < 135628
            case pos =>
              have hir : i = (135627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135627
            case neg =>
              by_cases h : i.val < 135629
              case pos =>
                have hir : i = (135628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135628
              case neg =>
                have hir : i = (135629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135629
          case neg =>
            by_cases h : i.val < 135631
            case pos =>
              have hir : i = (135630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135630
            case neg =>
              by_cases h : i.val < 135632
              case pos =>
                have hir : i = (135631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135631
              case neg =>
                have hir : i = (135632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135632
        case neg =>
          by_cases h : i.val < 135636
          case pos =>
            by_cases h : i.val < 135634
            case pos =>
              have hir : i = (135633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135633
            case neg =>
              by_cases h : i.val < 135635
              case pos =>
                have hir : i = (135634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135634
              case neg =>
                have hir : i = (135635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135635
          case neg =>
            by_cases h : i.val < 135638
            case pos =>
              by_cases h : i.val < 135637
              case pos =>
                have hir : i = (135636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135636
              case neg =>
                have hir : i = (135637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135637
            case neg =>
              by_cases h : i.val < 135639
              case pos =>
                have hir : i = (135638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135638
              case neg =>
                have hir : i = (135639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I019

end Elkies28.K28ScalarFactorization.Intervals
