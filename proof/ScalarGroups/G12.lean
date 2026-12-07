import ScalarRows.H119
import ScalarRows.H120
import ScalarRows.H121
import ScalarRows.H122
import ScalarRows.H123
import ScalarRows.H124
import ScalarRows.H125
import ScalarRows.H126
import ScalarRows.H127
import ScalarRows.H128
import ScalarRows.H129

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [145640,145740). -/
theorem I120 (i : Fin 149155) (hlo : 145640 ≤ i.val) (hhi : i.val < 145740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 145690
  case pos =>
    by_cases h : i.val < 145665
    case pos =>
      by_cases h : i.val < 145652
      case pos =>
        by_cases h : i.val < 145646
        case pos =>
          by_cases h : i.val < 145643
          case pos =>
            by_cases h : i.val < 145641
            case pos =>
              have hir : i = (145640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145640
            case neg =>
              by_cases h : i.val < 145642
              case pos =>
                have hir : i = (145641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145641
              case neg =>
                have hir : i = (145642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145642
          case neg =>
            by_cases h : i.val < 145644
            case pos =>
              have hir : i = (145643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145643
            case neg =>
              by_cases h : i.val < 145645
              case pos =>
                have hir : i = (145644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145644
              case neg =>
                have hir : i = (145645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145645
        case neg =>
          by_cases h : i.val < 145649
          case pos =>
            by_cases h : i.val < 145647
            case pos =>
              have hir : i = (145646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145646
            case neg =>
              by_cases h : i.val < 145648
              case pos =>
                have hir : i = (145647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145647
              case neg =>
                have hir : i = (145648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145648
          case neg =>
            by_cases h : i.val < 145650
            case pos =>
              have hir : i = (145649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145649
            case neg =>
              by_cases h : i.val < 145651
              case pos =>
                have hir : i = (145650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145650
              case neg =>
                have hir : i = (145651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145651
      case neg =>
        by_cases h : i.val < 145658
        case pos =>
          by_cases h : i.val < 145655
          case pos =>
            by_cases h : i.val < 145653
            case pos =>
              have hir : i = (145652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145652
            case neg =>
              by_cases h : i.val < 145654
              case pos =>
                have hir : i = (145653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145653
              case neg =>
                have hir : i = (145654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145654
          case neg =>
            by_cases h : i.val < 145656
            case pos =>
              have hir : i = (145655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145655
            case neg =>
              by_cases h : i.val < 145657
              case pos =>
                have hir : i = (145656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145656
              case neg =>
                have hir : i = (145657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145657
        case neg =>
          by_cases h : i.val < 145661
          case pos =>
            by_cases h : i.val < 145659
            case pos =>
              have hir : i = (145658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145658
            case neg =>
              by_cases h : i.val < 145660
              case pos =>
                have hir : i = (145659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145659
              case neg =>
                have hir : i = (145660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145660
          case neg =>
            by_cases h : i.val < 145663
            case pos =>
              by_cases h : i.val < 145662
              case pos =>
                have hir : i = (145661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145661
              case neg =>
                have hir : i = (145662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145662
            case neg =>
              by_cases h : i.val < 145664
              case pos =>
                have hir : i = (145663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145663
              case neg =>
                have hir : i = (145664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145664
    case neg =>
      by_cases h : i.val < 145677
      case pos =>
        by_cases h : i.val < 145671
        case pos =>
          by_cases h : i.val < 145668
          case pos =>
            by_cases h : i.val < 145666
            case pos =>
              have hir : i = (145665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145665
            case neg =>
              by_cases h : i.val < 145667
              case pos =>
                have hir : i = (145666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145666
              case neg =>
                have hir : i = (145667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145667
          case neg =>
            by_cases h : i.val < 145669
            case pos =>
              have hir : i = (145668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145668
            case neg =>
              by_cases h : i.val < 145670
              case pos =>
                have hir : i = (145669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145669
              case neg =>
                have hir : i = (145670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145670
        case neg =>
          by_cases h : i.val < 145674
          case pos =>
            by_cases h : i.val < 145672
            case pos =>
              have hir : i = (145671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145671
            case neg =>
              by_cases h : i.val < 145673
              case pos =>
                have hir : i = (145672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145672
              case neg =>
                have hir : i = (145673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145673
          case neg =>
            by_cases h : i.val < 145675
            case pos =>
              have hir : i = (145674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145674
            case neg =>
              by_cases h : i.val < 145676
              case pos =>
                have hir : i = (145675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145675
              case neg =>
                have hir : i = (145676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145676
      case neg =>
        by_cases h : i.val < 145683
        case pos =>
          by_cases h : i.val < 145680
          case pos =>
            by_cases h : i.val < 145678
            case pos =>
              have hir : i = (145677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145677
            case neg =>
              by_cases h : i.val < 145679
              case pos =>
                have hir : i = (145678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145678
              case neg =>
                have hir : i = (145679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145679
          case neg =>
            by_cases h : i.val < 145681
            case pos =>
              have hir : i = (145680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145680
            case neg =>
              by_cases h : i.val < 145682
              case pos =>
                have hir : i = (145681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145681
              case neg =>
                have hir : i = (145682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145682
        case neg =>
          by_cases h : i.val < 145686
          case pos =>
            by_cases h : i.val < 145684
            case pos =>
              have hir : i = (145683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145683
            case neg =>
              by_cases h : i.val < 145685
              case pos =>
                have hir : i = (145684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145684
              case neg =>
                have hir : i = (145685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145685
          case neg =>
            by_cases h : i.val < 145688
            case pos =>
              by_cases h : i.val < 145687
              case pos =>
                have hir : i = (145686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145686
              case neg =>
                have hir : i = (145687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145687
            case neg =>
              by_cases h : i.val < 145689
              case pos =>
                have hir : i = (145688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145688
              case neg =>
                have hir : i = (145689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145689
  case neg =>
    by_cases h : i.val < 145715
    case pos =>
      by_cases h : i.val < 145702
      case pos =>
        by_cases h : i.val < 145696
        case pos =>
          by_cases h : i.val < 145693
          case pos =>
            by_cases h : i.val < 145691
            case pos =>
              have hir : i = (145690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145690
            case neg =>
              by_cases h : i.val < 145692
              case pos =>
                have hir : i = (145691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145691
              case neg =>
                have hir : i = (145692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145692
          case neg =>
            by_cases h : i.val < 145694
            case pos =>
              have hir : i = (145693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145693
            case neg =>
              by_cases h : i.val < 145695
              case pos =>
                have hir : i = (145694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145694
              case neg =>
                have hir : i = (145695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145695
        case neg =>
          by_cases h : i.val < 145699
          case pos =>
            by_cases h : i.val < 145697
            case pos =>
              have hir : i = (145696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145696
            case neg =>
              by_cases h : i.val < 145698
              case pos =>
                have hir : i = (145697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145697
              case neg =>
                have hir : i = (145698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145698
          case neg =>
            by_cases h : i.val < 145700
            case pos =>
              have hir : i = (145699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145699
            case neg =>
              by_cases h : i.val < 145701
              case pos =>
                have hir : i = (145700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145700
              case neg =>
                have hir : i = (145701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145701
      case neg =>
        by_cases h : i.val < 145708
        case pos =>
          by_cases h : i.val < 145705
          case pos =>
            by_cases h : i.val < 145703
            case pos =>
              have hir : i = (145702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145702
            case neg =>
              by_cases h : i.val < 145704
              case pos =>
                have hir : i = (145703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145703
              case neg =>
                have hir : i = (145704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145704
          case neg =>
            by_cases h : i.val < 145706
            case pos =>
              have hir : i = (145705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145705
            case neg =>
              by_cases h : i.val < 145707
              case pos =>
                have hir : i = (145706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145706
              case neg =>
                have hir : i = (145707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145707
        case neg =>
          by_cases h : i.val < 145711
          case pos =>
            by_cases h : i.val < 145709
            case pos =>
              have hir : i = (145708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145708
            case neg =>
              by_cases h : i.val < 145710
              case pos =>
                have hir : i = (145709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145709
              case neg =>
                have hir : i = (145710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145710
          case neg =>
            by_cases h : i.val < 145713
            case pos =>
              by_cases h : i.val < 145712
              case pos =>
                have hir : i = (145711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145711
              case neg =>
                have hir : i = (145712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145712
            case neg =>
              by_cases h : i.val < 145714
              case pos =>
                have hir : i = (145713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145713
              case neg =>
                have hir : i = (145714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145714
    case neg =>
      by_cases h : i.val < 145727
      case pos =>
        by_cases h : i.val < 145721
        case pos =>
          by_cases h : i.val < 145718
          case pos =>
            by_cases h : i.val < 145716
            case pos =>
              have hir : i = (145715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145715
            case neg =>
              by_cases h : i.val < 145717
              case pos =>
                have hir : i = (145716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145716
              case neg =>
                have hir : i = (145717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145717
          case neg =>
            by_cases h : i.val < 145719
            case pos =>
              have hir : i = (145718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145718
            case neg =>
              by_cases h : i.val < 145720
              case pos =>
                have hir : i = (145719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145719
              case neg =>
                have hir : i = (145720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145720
        case neg =>
          by_cases h : i.val < 145724
          case pos =>
            by_cases h : i.val < 145722
            case pos =>
              have hir : i = (145721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145721
            case neg =>
              by_cases h : i.val < 145723
              case pos =>
                have hir : i = (145722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145722
              case neg =>
                have hir : i = (145723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145723
          case neg =>
            by_cases h : i.val < 145725
            case pos =>
              have hir : i = (145724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145724
            case neg =>
              by_cases h : i.val < 145726
              case pos =>
                have hir : i = (145725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145725
              case neg =>
                have hir : i = (145726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145726
      case neg =>
        by_cases h : i.val < 145733
        case pos =>
          by_cases h : i.val < 145730
          case pos =>
            by_cases h : i.val < 145728
            case pos =>
              have hir : i = (145727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145727
            case neg =>
              by_cases h : i.val < 145729
              case pos =>
                have hir : i = (145728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145728
              case neg =>
                have hir : i = (145729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145729
          case neg =>
            by_cases h : i.val < 145731
            case pos =>
              have hir : i = (145730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145730
            case neg =>
              by_cases h : i.val < 145732
              case pos =>
                have hir : i = (145731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145731
              case neg =>
                have hir : i = (145732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145732
        case neg =>
          by_cases h : i.val < 145736
          case pos =>
            by_cases h : i.val < 145734
            case pos =>
              have hir : i = (145733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145733
            case neg =>
              by_cases h : i.val < 145735
              case pos =>
                have hir : i = (145734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145734
              case neg =>
                have hir : i = (145735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145735
          case neg =>
            by_cases h : i.val < 145738
            case pos =>
              by_cases h : i.val < 145737
              case pos =>
                have hir : i = (145736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145736
              case neg =>
                have hir : i = (145737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145737
            case neg =>
              by_cases h : i.val < 145739
              case pos =>
                have hir : i = (145738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145738
              case neg =>
                have hir : i = (145739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I120

/-- The complete scalar relation interval [145740,145840). -/
theorem I121 (i : Fin 149155) (hlo : 145740 ≤ i.val) (hhi : i.val < 145840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 145790
  case pos =>
    by_cases h : i.val < 145765
    case pos =>
      by_cases h : i.val < 145752
      case pos =>
        by_cases h : i.val < 145746
        case pos =>
          by_cases h : i.val < 145743
          case pos =>
            by_cases h : i.val < 145741
            case pos =>
              have hir : i = (145740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145740
            case neg =>
              by_cases h : i.val < 145742
              case pos =>
                have hir : i = (145741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145741
              case neg =>
                have hir : i = (145742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145742
          case neg =>
            by_cases h : i.val < 145744
            case pos =>
              have hir : i = (145743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145743
            case neg =>
              by_cases h : i.val < 145745
              case pos =>
                have hir : i = (145744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145744
              case neg =>
                have hir : i = (145745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145745
        case neg =>
          by_cases h : i.val < 145749
          case pos =>
            by_cases h : i.val < 145747
            case pos =>
              have hir : i = (145746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145746
            case neg =>
              by_cases h : i.val < 145748
              case pos =>
                have hir : i = (145747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145747
              case neg =>
                have hir : i = (145748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145748
          case neg =>
            by_cases h : i.val < 145750
            case pos =>
              have hir : i = (145749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145749
            case neg =>
              by_cases h : i.val < 145751
              case pos =>
                have hir : i = (145750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145750
              case neg =>
                have hir : i = (145751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145751
      case neg =>
        by_cases h : i.val < 145758
        case pos =>
          by_cases h : i.val < 145755
          case pos =>
            by_cases h : i.val < 145753
            case pos =>
              have hir : i = (145752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145752
            case neg =>
              by_cases h : i.val < 145754
              case pos =>
                have hir : i = (145753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145753
              case neg =>
                have hir : i = (145754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145754
          case neg =>
            by_cases h : i.val < 145756
            case pos =>
              have hir : i = (145755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145755
            case neg =>
              by_cases h : i.val < 145757
              case pos =>
                have hir : i = (145756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145756
              case neg =>
                have hir : i = (145757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145757
        case neg =>
          by_cases h : i.val < 145761
          case pos =>
            by_cases h : i.val < 145759
            case pos =>
              have hir : i = (145758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145758
            case neg =>
              by_cases h : i.val < 145760
              case pos =>
                have hir : i = (145759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145759
              case neg =>
                have hir : i = (145760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145760
          case neg =>
            by_cases h : i.val < 145763
            case pos =>
              by_cases h : i.val < 145762
              case pos =>
                have hir : i = (145761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145761
              case neg =>
                have hir : i = (145762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145762
            case neg =>
              by_cases h : i.val < 145764
              case pos =>
                have hir : i = (145763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145763
              case neg =>
                have hir : i = (145764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145764
    case neg =>
      by_cases h : i.val < 145777
      case pos =>
        by_cases h : i.val < 145771
        case pos =>
          by_cases h : i.val < 145768
          case pos =>
            by_cases h : i.val < 145766
            case pos =>
              have hir : i = (145765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145765
            case neg =>
              by_cases h : i.val < 145767
              case pos =>
                have hir : i = (145766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145766
              case neg =>
                have hir : i = (145767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145767
          case neg =>
            by_cases h : i.val < 145769
            case pos =>
              have hir : i = (145768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145768
            case neg =>
              by_cases h : i.val < 145770
              case pos =>
                have hir : i = (145769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145769
              case neg =>
                have hir : i = (145770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145770
        case neg =>
          by_cases h : i.val < 145774
          case pos =>
            by_cases h : i.val < 145772
            case pos =>
              have hir : i = (145771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145771
            case neg =>
              by_cases h : i.val < 145773
              case pos =>
                have hir : i = (145772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145772
              case neg =>
                have hir : i = (145773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145773
          case neg =>
            by_cases h : i.val < 145775
            case pos =>
              have hir : i = (145774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145774
            case neg =>
              by_cases h : i.val < 145776
              case pos =>
                have hir : i = (145775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145775
              case neg =>
                have hir : i = (145776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145776
      case neg =>
        by_cases h : i.val < 145783
        case pos =>
          by_cases h : i.val < 145780
          case pos =>
            by_cases h : i.val < 145778
            case pos =>
              have hir : i = (145777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145777
            case neg =>
              by_cases h : i.val < 145779
              case pos =>
                have hir : i = (145778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145778
              case neg =>
                have hir : i = (145779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145779
          case neg =>
            by_cases h : i.val < 145781
            case pos =>
              have hir : i = (145780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145780
            case neg =>
              by_cases h : i.val < 145782
              case pos =>
                have hir : i = (145781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145781
              case neg =>
                have hir : i = (145782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145782
        case neg =>
          by_cases h : i.val < 145786
          case pos =>
            by_cases h : i.val < 145784
            case pos =>
              have hir : i = (145783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145783
            case neg =>
              by_cases h : i.val < 145785
              case pos =>
                have hir : i = (145784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145784
              case neg =>
                have hir : i = (145785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145785
          case neg =>
            by_cases h : i.val < 145788
            case pos =>
              by_cases h : i.val < 145787
              case pos =>
                have hir : i = (145786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145786
              case neg =>
                have hir : i = (145787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145787
            case neg =>
              by_cases h : i.val < 145789
              case pos =>
                have hir : i = (145788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145788
              case neg =>
                have hir : i = (145789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145789
  case neg =>
    by_cases h : i.val < 145815
    case pos =>
      by_cases h : i.val < 145802
      case pos =>
        by_cases h : i.val < 145796
        case pos =>
          by_cases h : i.val < 145793
          case pos =>
            by_cases h : i.val < 145791
            case pos =>
              have hir : i = (145790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145790
            case neg =>
              by_cases h : i.val < 145792
              case pos =>
                have hir : i = (145791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145791
              case neg =>
                have hir : i = (145792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145792
          case neg =>
            by_cases h : i.val < 145794
            case pos =>
              have hir : i = (145793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145793
            case neg =>
              by_cases h : i.val < 145795
              case pos =>
                have hir : i = (145794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145794
              case neg =>
                have hir : i = (145795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145795
        case neg =>
          by_cases h : i.val < 145799
          case pos =>
            by_cases h : i.val < 145797
            case pos =>
              have hir : i = (145796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145796
            case neg =>
              by_cases h : i.val < 145798
              case pos =>
                have hir : i = (145797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145797
              case neg =>
                have hir : i = (145798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145798
          case neg =>
            by_cases h : i.val < 145800
            case pos =>
              have hir : i = (145799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145799
            case neg =>
              by_cases h : i.val < 145801
              case pos =>
                have hir : i = (145800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145800
              case neg =>
                have hir : i = (145801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145801
      case neg =>
        by_cases h : i.val < 145808
        case pos =>
          by_cases h : i.val < 145805
          case pos =>
            by_cases h : i.val < 145803
            case pos =>
              have hir : i = (145802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145802
            case neg =>
              by_cases h : i.val < 145804
              case pos =>
                have hir : i = (145803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145803
              case neg =>
                have hir : i = (145804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145804
          case neg =>
            by_cases h : i.val < 145806
            case pos =>
              have hir : i = (145805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145805
            case neg =>
              by_cases h : i.val < 145807
              case pos =>
                have hir : i = (145806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145806
              case neg =>
                have hir : i = (145807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145807
        case neg =>
          by_cases h : i.val < 145811
          case pos =>
            by_cases h : i.val < 145809
            case pos =>
              have hir : i = (145808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145808
            case neg =>
              by_cases h : i.val < 145810
              case pos =>
                have hir : i = (145809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145809
              case neg =>
                have hir : i = (145810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145810
          case neg =>
            by_cases h : i.val < 145813
            case pos =>
              by_cases h : i.val < 145812
              case pos =>
                have hir : i = (145811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145811
              case neg =>
                have hir : i = (145812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145812
            case neg =>
              by_cases h : i.val < 145814
              case pos =>
                have hir : i = (145813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145813
              case neg =>
                have hir : i = (145814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145814
    case neg =>
      by_cases h : i.val < 145827
      case pos =>
        by_cases h : i.val < 145821
        case pos =>
          by_cases h : i.val < 145818
          case pos =>
            by_cases h : i.val < 145816
            case pos =>
              have hir : i = (145815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145815
            case neg =>
              by_cases h : i.val < 145817
              case pos =>
                have hir : i = (145816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145816
              case neg =>
                have hir : i = (145817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145817
          case neg =>
            by_cases h : i.val < 145819
            case pos =>
              have hir : i = (145818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145818
            case neg =>
              by_cases h : i.val < 145820
              case pos =>
                have hir : i = (145819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145819
              case neg =>
                have hir : i = (145820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145820
        case neg =>
          by_cases h : i.val < 145824
          case pos =>
            by_cases h : i.val < 145822
            case pos =>
              have hir : i = (145821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145821
            case neg =>
              by_cases h : i.val < 145823
              case pos =>
                have hir : i = (145822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145822
              case neg =>
                have hir : i = (145823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145823
          case neg =>
            by_cases h : i.val < 145825
            case pos =>
              have hir : i = (145824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145824
            case neg =>
              by_cases h : i.val < 145826
              case pos =>
                have hir : i = (145825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145825
              case neg =>
                have hir : i = (145826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145826
      case neg =>
        by_cases h : i.val < 145833
        case pos =>
          by_cases h : i.val < 145830
          case pos =>
            by_cases h : i.val < 145828
            case pos =>
              have hir : i = (145827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145827
            case neg =>
              by_cases h : i.val < 145829
              case pos =>
                have hir : i = (145828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145828
              case neg =>
                have hir : i = (145829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145829
          case neg =>
            by_cases h : i.val < 145831
            case pos =>
              have hir : i = (145830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145830
            case neg =>
              by_cases h : i.val < 145832
              case pos =>
                have hir : i = (145831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145831
              case neg =>
                have hir : i = (145832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145832
        case neg =>
          by_cases h : i.val < 145836
          case pos =>
            by_cases h : i.val < 145834
            case pos =>
              have hir : i = (145833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145833
            case neg =>
              by_cases h : i.val < 145835
              case pos =>
                have hir : i = (145834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145834
              case neg =>
                have hir : i = (145835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145835
          case neg =>
            by_cases h : i.val < 145838
            case pos =>
              by_cases h : i.val < 145837
              case pos =>
                have hir : i = (145836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145836
              case neg =>
                have hir : i = (145837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145837
            case neg =>
              by_cases h : i.val < 145839
              case pos =>
                have hir : i = (145838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145838
              case neg =>
                have hir : i = (145839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I121

/-- The complete scalar relation interval [145840,145940). -/
theorem I122 (i : Fin 149155) (hlo : 145840 ≤ i.val) (hhi : i.val < 145940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 145890
  case pos =>
    by_cases h : i.val < 145865
    case pos =>
      by_cases h : i.val < 145852
      case pos =>
        by_cases h : i.val < 145846
        case pos =>
          by_cases h : i.val < 145843
          case pos =>
            by_cases h : i.val < 145841
            case pos =>
              have hir : i = (145840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145840
            case neg =>
              by_cases h : i.val < 145842
              case pos =>
                have hir : i = (145841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145841
              case neg =>
                have hir : i = (145842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145842
          case neg =>
            by_cases h : i.val < 145844
            case pos =>
              have hir : i = (145843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145843
            case neg =>
              by_cases h : i.val < 145845
              case pos =>
                have hir : i = (145844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145844
              case neg =>
                have hir : i = (145845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145845
        case neg =>
          by_cases h : i.val < 145849
          case pos =>
            by_cases h : i.val < 145847
            case pos =>
              have hir : i = (145846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145846
            case neg =>
              by_cases h : i.val < 145848
              case pos =>
                have hir : i = (145847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145847
              case neg =>
                have hir : i = (145848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145848
          case neg =>
            by_cases h : i.val < 145850
            case pos =>
              have hir : i = (145849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145849
            case neg =>
              by_cases h : i.val < 145851
              case pos =>
                have hir : i = (145850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145850
              case neg =>
                have hir : i = (145851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145851
      case neg =>
        by_cases h : i.val < 145858
        case pos =>
          by_cases h : i.val < 145855
          case pos =>
            by_cases h : i.val < 145853
            case pos =>
              have hir : i = (145852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145852
            case neg =>
              by_cases h : i.val < 145854
              case pos =>
                have hir : i = (145853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145853
              case neg =>
                have hir : i = (145854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145854
          case neg =>
            by_cases h : i.val < 145856
            case pos =>
              have hir : i = (145855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145855
            case neg =>
              by_cases h : i.val < 145857
              case pos =>
                have hir : i = (145856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145856
              case neg =>
                have hir : i = (145857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145857
        case neg =>
          by_cases h : i.val < 145861
          case pos =>
            by_cases h : i.val < 145859
            case pos =>
              have hir : i = (145858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145858
            case neg =>
              by_cases h : i.val < 145860
              case pos =>
                have hir : i = (145859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145859
              case neg =>
                have hir : i = (145860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145860
          case neg =>
            by_cases h : i.val < 145863
            case pos =>
              by_cases h : i.val < 145862
              case pos =>
                have hir : i = (145861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145861
              case neg =>
                have hir : i = (145862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145862
            case neg =>
              by_cases h : i.val < 145864
              case pos =>
                have hir : i = (145863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145863
              case neg =>
                have hir : i = (145864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145864
    case neg =>
      by_cases h : i.val < 145877
      case pos =>
        by_cases h : i.val < 145871
        case pos =>
          by_cases h : i.val < 145868
          case pos =>
            by_cases h : i.val < 145866
            case pos =>
              have hir : i = (145865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145865
            case neg =>
              by_cases h : i.val < 145867
              case pos =>
                have hir : i = (145866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145866
              case neg =>
                have hir : i = (145867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145867
          case neg =>
            by_cases h : i.val < 145869
            case pos =>
              have hir : i = (145868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145868
            case neg =>
              by_cases h : i.val < 145870
              case pos =>
                have hir : i = (145869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145869
              case neg =>
                have hir : i = (145870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145870
        case neg =>
          by_cases h : i.val < 145874
          case pos =>
            by_cases h : i.val < 145872
            case pos =>
              have hir : i = (145871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145871
            case neg =>
              by_cases h : i.val < 145873
              case pos =>
                have hir : i = (145872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145872
              case neg =>
                have hir : i = (145873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145873
          case neg =>
            by_cases h : i.val < 145875
            case pos =>
              have hir : i = (145874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145874
            case neg =>
              by_cases h : i.val < 145876
              case pos =>
                have hir : i = (145875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145875
              case neg =>
                have hir : i = (145876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145876
      case neg =>
        by_cases h : i.val < 145883
        case pos =>
          by_cases h : i.val < 145880
          case pos =>
            by_cases h : i.val < 145878
            case pos =>
              have hir : i = (145877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145877
            case neg =>
              by_cases h : i.val < 145879
              case pos =>
                have hir : i = (145878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145878
              case neg =>
                have hir : i = (145879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145879
          case neg =>
            by_cases h : i.val < 145881
            case pos =>
              have hir : i = (145880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145880
            case neg =>
              by_cases h : i.val < 145882
              case pos =>
                have hir : i = (145881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145881
              case neg =>
                have hir : i = (145882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145882
        case neg =>
          by_cases h : i.val < 145886
          case pos =>
            by_cases h : i.val < 145884
            case pos =>
              have hir : i = (145883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145883
            case neg =>
              by_cases h : i.val < 145885
              case pos =>
                have hir : i = (145884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145884
              case neg =>
                have hir : i = (145885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145885
          case neg =>
            by_cases h : i.val < 145888
            case pos =>
              by_cases h : i.val < 145887
              case pos =>
                have hir : i = (145886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145886
              case neg =>
                have hir : i = (145887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145887
            case neg =>
              by_cases h : i.val < 145889
              case pos =>
                have hir : i = (145888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145888
              case neg =>
                have hir : i = (145889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145889
  case neg =>
    by_cases h : i.val < 145915
    case pos =>
      by_cases h : i.val < 145902
      case pos =>
        by_cases h : i.val < 145896
        case pos =>
          by_cases h : i.val < 145893
          case pos =>
            by_cases h : i.val < 145891
            case pos =>
              have hir : i = (145890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145890
            case neg =>
              by_cases h : i.val < 145892
              case pos =>
                have hir : i = (145891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145891
              case neg =>
                have hir : i = (145892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145892
          case neg =>
            by_cases h : i.val < 145894
            case pos =>
              have hir : i = (145893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145893
            case neg =>
              by_cases h : i.val < 145895
              case pos =>
                have hir : i = (145894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145894
              case neg =>
                have hir : i = (145895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145895
        case neg =>
          by_cases h : i.val < 145899
          case pos =>
            by_cases h : i.val < 145897
            case pos =>
              have hir : i = (145896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145896
            case neg =>
              by_cases h : i.val < 145898
              case pos =>
                have hir : i = (145897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145897
              case neg =>
                have hir : i = (145898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145898
          case neg =>
            by_cases h : i.val < 145900
            case pos =>
              have hir : i = (145899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145899
            case neg =>
              by_cases h : i.val < 145901
              case pos =>
                have hir : i = (145900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145900
              case neg =>
                have hir : i = (145901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145901
      case neg =>
        by_cases h : i.val < 145908
        case pos =>
          by_cases h : i.val < 145905
          case pos =>
            by_cases h : i.val < 145903
            case pos =>
              have hir : i = (145902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145902
            case neg =>
              by_cases h : i.val < 145904
              case pos =>
                have hir : i = (145903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145903
              case neg =>
                have hir : i = (145904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145904
          case neg =>
            by_cases h : i.val < 145906
            case pos =>
              have hir : i = (145905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145905
            case neg =>
              by_cases h : i.val < 145907
              case pos =>
                have hir : i = (145906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145906
              case neg =>
                have hir : i = (145907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145907
        case neg =>
          by_cases h : i.val < 145911
          case pos =>
            by_cases h : i.val < 145909
            case pos =>
              have hir : i = (145908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145908
            case neg =>
              by_cases h : i.val < 145910
              case pos =>
                have hir : i = (145909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145909
              case neg =>
                have hir : i = (145910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145910
          case neg =>
            by_cases h : i.val < 145913
            case pos =>
              by_cases h : i.val < 145912
              case pos =>
                have hir : i = (145911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145911
              case neg =>
                have hir : i = (145912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145912
            case neg =>
              by_cases h : i.val < 145914
              case pos =>
                have hir : i = (145913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145913
              case neg =>
                have hir : i = (145914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145914
    case neg =>
      by_cases h : i.val < 145927
      case pos =>
        by_cases h : i.val < 145921
        case pos =>
          by_cases h : i.val < 145918
          case pos =>
            by_cases h : i.val < 145916
            case pos =>
              have hir : i = (145915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145915
            case neg =>
              by_cases h : i.val < 145917
              case pos =>
                have hir : i = (145916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145916
              case neg =>
                have hir : i = (145917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145917
          case neg =>
            by_cases h : i.val < 145919
            case pos =>
              have hir : i = (145918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145918
            case neg =>
              by_cases h : i.val < 145920
              case pos =>
                have hir : i = (145919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145919
              case neg =>
                have hir : i = (145920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145920
        case neg =>
          by_cases h : i.val < 145924
          case pos =>
            by_cases h : i.val < 145922
            case pos =>
              have hir : i = (145921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145921
            case neg =>
              by_cases h : i.val < 145923
              case pos =>
                have hir : i = (145922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145922
              case neg =>
                have hir : i = (145923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145923
          case neg =>
            by_cases h : i.val < 145925
            case pos =>
              have hir : i = (145924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145924
            case neg =>
              by_cases h : i.val < 145926
              case pos =>
                have hir : i = (145925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145925
              case neg =>
                have hir : i = (145926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145926
      case neg =>
        by_cases h : i.val < 145933
        case pos =>
          by_cases h : i.val < 145930
          case pos =>
            by_cases h : i.val < 145928
            case pos =>
              have hir : i = (145927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145927
            case neg =>
              by_cases h : i.val < 145929
              case pos =>
                have hir : i = (145928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145928
              case neg =>
                have hir : i = (145929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145929
          case neg =>
            by_cases h : i.val < 145931
            case pos =>
              have hir : i = (145930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145930
            case neg =>
              by_cases h : i.val < 145932
              case pos =>
                have hir : i = (145931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145931
              case neg =>
                have hir : i = (145932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145932
        case neg =>
          by_cases h : i.val < 145936
          case pos =>
            by_cases h : i.val < 145934
            case pos =>
              have hir : i = (145933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145933
            case neg =>
              by_cases h : i.val < 145935
              case pos =>
                have hir : i = (145934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145934
              case neg =>
                have hir : i = (145935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145935
          case neg =>
            by_cases h : i.val < 145938
            case pos =>
              by_cases h : i.val < 145937
              case pos =>
                have hir : i = (145936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145936
              case neg =>
                have hir : i = (145937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145937
            case neg =>
              by_cases h : i.val < 145939
              case pos =>
                have hir : i = (145938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145938
              case neg =>
                have hir : i = (145939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I122

/-- The complete scalar relation interval [145940,146040). -/
theorem I123 (i : Fin 149155) (hlo : 145940 ≤ i.val) (hhi : i.val < 146040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 145990
  case pos =>
    by_cases h : i.val < 145965
    case pos =>
      by_cases h : i.val < 145952
      case pos =>
        by_cases h : i.val < 145946
        case pos =>
          by_cases h : i.val < 145943
          case pos =>
            by_cases h : i.val < 145941
            case pos =>
              have hir : i = (145940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145940
            case neg =>
              by_cases h : i.val < 145942
              case pos =>
                have hir : i = (145941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145941
              case neg =>
                have hir : i = (145942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145942
          case neg =>
            by_cases h : i.val < 145944
            case pos =>
              have hir : i = (145943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145943
            case neg =>
              by_cases h : i.val < 145945
              case pos =>
                have hir : i = (145944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145944
              case neg =>
                have hir : i = (145945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145945
        case neg =>
          by_cases h : i.val < 145949
          case pos =>
            by_cases h : i.val < 145947
            case pos =>
              have hir : i = (145946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145946
            case neg =>
              by_cases h : i.val < 145948
              case pos =>
                have hir : i = (145947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145947
              case neg =>
                have hir : i = (145948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145948
          case neg =>
            by_cases h : i.val < 145950
            case pos =>
              have hir : i = (145949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145949
            case neg =>
              by_cases h : i.val < 145951
              case pos =>
                have hir : i = (145950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145950
              case neg =>
                have hir : i = (145951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145951
      case neg =>
        by_cases h : i.val < 145958
        case pos =>
          by_cases h : i.val < 145955
          case pos =>
            by_cases h : i.val < 145953
            case pos =>
              have hir : i = (145952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145952
            case neg =>
              by_cases h : i.val < 145954
              case pos =>
                have hir : i = (145953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145953
              case neg =>
                have hir : i = (145954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145954
          case neg =>
            by_cases h : i.val < 145956
            case pos =>
              have hir : i = (145955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145955
            case neg =>
              by_cases h : i.val < 145957
              case pos =>
                have hir : i = (145956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145956
              case neg =>
                have hir : i = (145957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145957
        case neg =>
          by_cases h : i.val < 145961
          case pos =>
            by_cases h : i.val < 145959
            case pos =>
              have hir : i = (145958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145958
            case neg =>
              by_cases h : i.val < 145960
              case pos =>
                have hir : i = (145959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145959
              case neg =>
                have hir : i = (145960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145960
          case neg =>
            by_cases h : i.val < 145963
            case pos =>
              by_cases h : i.val < 145962
              case pos =>
                have hir : i = (145961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145961
              case neg =>
                have hir : i = (145962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145962
            case neg =>
              by_cases h : i.val < 145964
              case pos =>
                have hir : i = (145963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145963
              case neg =>
                have hir : i = (145964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145964
    case neg =>
      by_cases h : i.val < 145977
      case pos =>
        by_cases h : i.val < 145971
        case pos =>
          by_cases h : i.val < 145968
          case pos =>
            by_cases h : i.val < 145966
            case pos =>
              have hir : i = (145965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145965
            case neg =>
              by_cases h : i.val < 145967
              case pos =>
                have hir : i = (145966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145966
              case neg =>
                have hir : i = (145967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145967
          case neg =>
            by_cases h : i.val < 145969
            case pos =>
              have hir : i = (145968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145968
            case neg =>
              by_cases h : i.val < 145970
              case pos =>
                have hir : i = (145969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145969
              case neg =>
                have hir : i = (145970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145970
        case neg =>
          by_cases h : i.val < 145974
          case pos =>
            by_cases h : i.val < 145972
            case pos =>
              have hir : i = (145971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145971
            case neg =>
              by_cases h : i.val < 145973
              case pos =>
                have hir : i = (145972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145972
              case neg =>
                have hir : i = (145973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145973
          case neg =>
            by_cases h : i.val < 145975
            case pos =>
              have hir : i = (145974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145974
            case neg =>
              by_cases h : i.val < 145976
              case pos =>
                have hir : i = (145975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145975
              case neg =>
                have hir : i = (145976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145976
      case neg =>
        by_cases h : i.val < 145983
        case pos =>
          by_cases h : i.val < 145980
          case pos =>
            by_cases h : i.val < 145978
            case pos =>
              have hir : i = (145977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145977
            case neg =>
              by_cases h : i.val < 145979
              case pos =>
                have hir : i = (145978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145978
              case neg =>
                have hir : i = (145979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145979
          case neg =>
            by_cases h : i.val < 145981
            case pos =>
              have hir : i = (145980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145980
            case neg =>
              by_cases h : i.val < 145982
              case pos =>
                have hir : i = (145981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145981
              case neg =>
                have hir : i = (145982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145982
        case neg =>
          by_cases h : i.val < 145986
          case pos =>
            by_cases h : i.val < 145984
            case pos =>
              have hir : i = (145983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145983
            case neg =>
              by_cases h : i.val < 145985
              case pos =>
                have hir : i = (145984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145984
              case neg =>
                have hir : i = (145985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145985
          case neg =>
            by_cases h : i.val < 145988
            case pos =>
              by_cases h : i.val < 145987
              case pos =>
                have hir : i = (145986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145986
              case neg =>
                have hir : i = (145987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145987
            case neg =>
              by_cases h : i.val < 145989
              case pos =>
                have hir : i = (145988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145988
              case neg =>
                have hir : i = (145989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145989
  case neg =>
    by_cases h : i.val < 146015
    case pos =>
      by_cases h : i.val < 146002
      case pos =>
        by_cases h : i.val < 145996
        case pos =>
          by_cases h : i.val < 145993
          case pos =>
            by_cases h : i.val < 145991
            case pos =>
              have hir : i = (145990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145990
            case neg =>
              by_cases h : i.val < 145992
              case pos =>
                have hir : i = (145991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145991
              case neg =>
                have hir : i = (145992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145992
          case neg =>
            by_cases h : i.val < 145994
            case pos =>
              have hir : i = (145993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145993
            case neg =>
              by_cases h : i.val < 145995
              case pos =>
                have hir : i = (145994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145994
              case neg =>
                have hir : i = (145995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145995
        case neg =>
          by_cases h : i.val < 145999
          case pos =>
            by_cases h : i.val < 145997
            case pos =>
              have hir : i = (145996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145996
            case neg =>
              by_cases h : i.val < 145998
              case pos =>
                have hir : i = (145997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145997
              case neg =>
                have hir : i = (145998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145998
          case neg =>
            by_cases h : i.val < 146000
            case pos =>
              have hir : i = (145999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145999
            case neg =>
              by_cases h : i.val < 146001
              case pos =>
                have hir : i = (146000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146000
              case neg =>
                have hir : i = (146001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146001
      case neg =>
        by_cases h : i.val < 146008
        case pos =>
          by_cases h : i.val < 146005
          case pos =>
            by_cases h : i.val < 146003
            case pos =>
              have hir : i = (146002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146002
            case neg =>
              by_cases h : i.val < 146004
              case pos =>
                have hir : i = (146003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146003
              case neg =>
                have hir : i = (146004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146004
          case neg =>
            by_cases h : i.val < 146006
            case pos =>
              have hir : i = (146005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146005
            case neg =>
              by_cases h : i.val < 146007
              case pos =>
                have hir : i = (146006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146006
              case neg =>
                have hir : i = (146007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146007
        case neg =>
          by_cases h : i.val < 146011
          case pos =>
            by_cases h : i.val < 146009
            case pos =>
              have hir : i = (146008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146008
            case neg =>
              by_cases h : i.val < 146010
              case pos =>
                have hir : i = (146009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146009
              case neg =>
                have hir : i = (146010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146010
          case neg =>
            by_cases h : i.val < 146013
            case pos =>
              by_cases h : i.val < 146012
              case pos =>
                have hir : i = (146011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146011
              case neg =>
                have hir : i = (146012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146012
            case neg =>
              by_cases h : i.val < 146014
              case pos =>
                have hir : i = (146013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146013
              case neg =>
                have hir : i = (146014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146014
    case neg =>
      by_cases h : i.val < 146027
      case pos =>
        by_cases h : i.val < 146021
        case pos =>
          by_cases h : i.val < 146018
          case pos =>
            by_cases h : i.val < 146016
            case pos =>
              have hir : i = (146015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146015
            case neg =>
              by_cases h : i.val < 146017
              case pos =>
                have hir : i = (146016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146016
              case neg =>
                have hir : i = (146017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146017
          case neg =>
            by_cases h : i.val < 146019
            case pos =>
              have hir : i = (146018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146018
            case neg =>
              by_cases h : i.val < 146020
              case pos =>
                have hir : i = (146019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146019
              case neg =>
                have hir : i = (146020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146020
        case neg =>
          by_cases h : i.val < 146024
          case pos =>
            by_cases h : i.val < 146022
            case pos =>
              have hir : i = (146021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146021
            case neg =>
              by_cases h : i.val < 146023
              case pos =>
                have hir : i = (146022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146022
              case neg =>
                have hir : i = (146023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146023
          case neg =>
            by_cases h : i.val < 146025
            case pos =>
              have hir : i = (146024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146024
            case neg =>
              by_cases h : i.val < 146026
              case pos =>
                have hir : i = (146025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146025
              case neg =>
                have hir : i = (146026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146026
      case neg =>
        by_cases h : i.val < 146033
        case pos =>
          by_cases h : i.val < 146030
          case pos =>
            by_cases h : i.val < 146028
            case pos =>
              have hir : i = (146027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146027
            case neg =>
              by_cases h : i.val < 146029
              case pos =>
                have hir : i = (146028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146028
              case neg =>
                have hir : i = (146029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146029
          case neg =>
            by_cases h : i.val < 146031
            case pos =>
              have hir : i = (146030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146030
            case neg =>
              by_cases h : i.val < 146032
              case pos =>
                have hir : i = (146031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146031
              case neg =>
                have hir : i = (146032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146032
        case neg =>
          by_cases h : i.val < 146036
          case pos =>
            by_cases h : i.val < 146034
            case pos =>
              have hir : i = (146033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146033
            case neg =>
              by_cases h : i.val < 146035
              case pos =>
                have hir : i = (146034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146034
              case neg =>
                have hir : i = (146035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146035
          case neg =>
            by_cases h : i.val < 146038
            case pos =>
              by_cases h : i.val < 146037
              case pos =>
                have hir : i = (146036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146036
              case neg =>
                have hir : i = (146037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146037
            case neg =>
              by_cases h : i.val < 146039
              case pos =>
                have hir : i = (146038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146038
              case neg =>
                have hir : i = (146039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I123

/-- The complete scalar relation interval [146040,146140). -/
theorem I124 (i : Fin 149155) (hlo : 146040 ≤ i.val) (hhi : i.val < 146140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 146090
  case pos =>
    by_cases h : i.val < 146065
    case pos =>
      by_cases h : i.val < 146052
      case pos =>
        by_cases h : i.val < 146046
        case pos =>
          by_cases h : i.val < 146043
          case pos =>
            by_cases h : i.val < 146041
            case pos =>
              have hir : i = (146040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146040
            case neg =>
              by_cases h : i.val < 146042
              case pos =>
                have hir : i = (146041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146041
              case neg =>
                have hir : i = (146042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146042
          case neg =>
            by_cases h : i.val < 146044
            case pos =>
              have hir : i = (146043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146043
            case neg =>
              by_cases h : i.val < 146045
              case pos =>
                have hir : i = (146044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146044
              case neg =>
                have hir : i = (146045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146045
        case neg =>
          by_cases h : i.val < 146049
          case pos =>
            by_cases h : i.val < 146047
            case pos =>
              have hir : i = (146046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146046
            case neg =>
              by_cases h : i.val < 146048
              case pos =>
                have hir : i = (146047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146047
              case neg =>
                have hir : i = (146048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146048
          case neg =>
            by_cases h : i.val < 146050
            case pos =>
              have hir : i = (146049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146049
            case neg =>
              by_cases h : i.val < 146051
              case pos =>
                have hir : i = (146050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146050
              case neg =>
                have hir : i = (146051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146051
      case neg =>
        by_cases h : i.val < 146058
        case pos =>
          by_cases h : i.val < 146055
          case pos =>
            by_cases h : i.val < 146053
            case pos =>
              have hir : i = (146052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146052
            case neg =>
              by_cases h : i.val < 146054
              case pos =>
                have hir : i = (146053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146053
              case neg =>
                have hir : i = (146054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146054
          case neg =>
            by_cases h : i.val < 146056
            case pos =>
              have hir : i = (146055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146055
            case neg =>
              by_cases h : i.val < 146057
              case pos =>
                have hir : i = (146056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146056
              case neg =>
                have hir : i = (146057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146057
        case neg =>
          by_cases h : i.val < 146061
          case pos =>
            by_cases h : i.val < 146059
            case pos =>
              have hir : i = (146058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146058
            case neg =>
              by_cases h : i.val < 146060
              case pos =>
                have hir : i = (146059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146059
              case neg =>
                have hir : i = (146060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146060
          case neg =>
            by_cases h : i.val < 146063
            case pos =>
              by_cases h : i.val < 146062
              case pos =>
                have hir : i = (146061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146061
              case neg =>
                have hir : i = (146062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146062
            case neg =>
              by_cases h : i.val < 146064
              case pos =>
                have hir : i = (146063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146063
              case neg =>
                have hir : i = (146064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146064
    case neg =>
      by_cases h : i.val < 146077
      case pos =>
        by_cases h : i.val < 146071
        case pos =>
          by_cases h : i.val < 146068
          case pos =>
            by_cases h : i.val < 146066
            case pos =>
              have hir : i = (146065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146065
            case neg =>
              by_cases h : i.val < 146067
              case pos =>
                have hir : i = (146066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146066
              case neg =>
                have hir : i = (146067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146067
          case neg =>
            by_cases h : i.val < 146069
            case pos =>
              have hir : i = (146068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146068
            case neg =>
              by_cases h : i.val < 146070
              case pos =>
                have hir : i = (146069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146069
              case neg =>
                have hir : i = (146070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146070
        case neg =>
          by_cases h : i.val < 146074
          case pos =>
            by_cases h : i.val < 146072
            case pos =>
              have hir : i = (146071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146071
            case neg =>
              by_cases h : i.val < 146073
              case pos =>
                have hir : i = (146072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146072
              case neg =>
                have hir : i = (146073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146073
          case neg =>
            by_cases h : i.val < 146075
            case pos =>
              have hir : i = (146074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146074
            case neg =>
              by_cases h : i.val < 146076
              case pos =>
                have hir : i = (146075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146075
              case neg =>
                have hir : i = (146076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146076
      case neg =>
        by_cases h : i.val < 146083
        case pos =>
          by_cases h : i.val < 146080
          case pos =>
            by_cases h : i.val < 146078
            case pos =>
              have hir : i = (146077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146077
            case neg =>
              by_cases h : i.val < 146079
              case pos =>
                have hir : i = (146078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146078
              case neg =>
                have hir : i = (146079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146079
          case neg =>
            by_cases h : i.val < 146081
            case pos =>
              have hir : i = (146080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146080
            case neg =>
              by_cases h : i.val < 146082
              case pos =>
                have hir : i = (146081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146081
              case neg =>
                have hir : i = (146082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146082
        case neg =>
          by_cases h : i.val < 146086
          case pos =>
            by_cases h : i.val < 146084
            case pos =>
              have hir : i = (146083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146083
            case neg =>
              by_cases h : i.val < 146085
              case pos =>
                have hir : i = (146084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146084
              case neg =>
                have hir : i = (146085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146085
          case neg =>
            by_cases h : i.val < 146088
            case pos =>
              by_cases h : i.val < 146087
              case pos =>
                have hir : i = (146086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146086
              case neg =>
                have hir : i = (146087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146087
            case neg =>
              by_cases h : i.val < 146089
              case pos =>
                have hir : i = (146088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146088
              case neg =>
                have hir : i = (146089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146089
  case neg =>
    by_cases h : i.val < 146115
    case pos =>
      by_cases h : i.val < 146102
      case pos =>
        by_cases h : i.val < 146096
        case pos =>
          by_cases h : i.val < 146093
          case pos =>
            by_cases h : i.val < 146091
            case pos =>
              have hir : i = (146090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146090
            case neg =>
              by_cases h : i.val < 146092
              case pos =>
                have hir : i = (146091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146091
              case neg =>
                have hir : i = (146092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146092
          case neg =>
            by_cases h : i.val < 146094
            case pos =>
              have hir : i = (146093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146093
            case neg =>
              by_cases h : i.val < 146095
              case pos =>
                have hir : i = (146094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146094
              case neg =>
                have hir : i = (146095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146095
        case neg =>
          by_cases h : i.val < 146099
          case pos =>
            by_cases h : i.val < 146097
            case pos =>
              have hir : i = (146096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146096
            case neg =>
              by_cases h : i.val < 146098
              case pos =>
                have hir : i = (146097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146097
              case neg =>
                have hir : i = (146098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146098
          case neg =>
            by_cases h : i.val < 146100
            case pos =>
              have hir : i = (146099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146099
            case neg =>
              by_cases h : i.val < 146101
              case pos =>
                have hir : i = (146100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146100
              case neg =>
                have hir : i = (146101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146101
      case neg =>
        by_cases h : i.val < 146108
        case pos =>
          by_cases h : i.val < 146105
          case pos =>
            by_cases h : i.val < 146103
            case pos =>
              have hir : i = (146102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146102
            case neg =>
              by_cases h : i.val < 146104
              case pos =>
                have hir : i = (146103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146103
              case neg =>
                have hir : i = (146104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146104
          case neg =>
            by_cases h : i.val < 146106
            case pos =>
              have hir : i = (146105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146105
            case neg =>
              by_cases h : i.val < 146107
              case pos =>
                have hir : i = (146106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146106
              case neg =>
                have hir : i = (146107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146107
        case neg =>
          by_cases h : i.val < 146111
          case pos =>
            by_cases h : i.val < 146109
            case pos =>
              have hir : i = (146108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146108
            case neg =>
              by_cases h : i.val < 146110
              case pos =>
                have hir : i = (146109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146109
              case neg =>
                have hir : i = (146110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146110
          case neg =>
            by_cases h : i.val < 146113
            case pos =>
              by_cases h : i.val < 146112
              case pos =>
                have hir : i = (146111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146111
              case neg =>
                have hir : i = (146112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146112
            case neg =>
              by_cases h : i.val < 146114
              case pos =>
                have hir : i = (146113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146113
              case neg =>
                have hir : i = (146114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146114
    case neg =>
      by_cases h : i.val < 146127
      case pos =>
        by_cases h : i.val < 146121
        case pos =>
          by_cases h : i.val < 146118
          case pos =>
            by_cases h : i.val < 146116
            case pos =>
              have hir : i = (146115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146115
            case neg =>
              by_cases h : i.val < 146117
              case pos =>
                have hir : i = (146116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146116
              case neg =>
                have hir : i = (146117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146117
          case neg =>
            by_cases h : i.val < 146119
            case pos =>
              have hir : i = (146118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146118
            case neg =>
              by_cases h : i.val < 146120
              case pos =>
                have hir : i = (146119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146119
              case neg =>
                have hir : i = (146120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146120
        case neg =>
          by_cases h : i.val < 146124
          case pos =>
            by_cases h : i.val < 146122
            case pos =>
              have hir : i = (146121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146121
            case neg =>
              by_cases h : i.val < 146123
              case pos =>
                have hir : i = (146122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146122
              case neg =>
                have hir : i = (146123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146123
          case neg =>
            by_cases h : i.val < 146125
            case pos =>
              have hir : i = (146124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146124
            case neg =>
              by_cases h : i.val < 146126
              case pos =>
                have hir : i = (146125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146125
              case neg =>
                have hir : i = (146126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146126
      case neg =>
        by_cases h : i.val < 146133
        case pos =>
          by_cases h : i.val < 146130
          case pos =>
            by_cases h : i.val < 146128
            case pos =>
              have hir : i = (146127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146127
            case neg =>
              by_cases h : i.val < 146129
              case pos =>
                have hir : i = (146128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146128
              case neg =>
                have hir : i = (146129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146129
          case neg =>
            by_cases h : i.val < 146131
            case pos =>
              have hir : i = (146130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146130
            case neg =>
              by_cases h : i.val < 146132
              case pos =>
                have hir : i = (146131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146131
              case neg =>
                have hir : i = (146132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146132
        case neg =>
          by_cases h : i.val < 146136
          case pos =>
            by_cases h : i.val < 146134
            case pos =>
              have hir : i = (146133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146133
            case neg =>
              by_cases h : i.val < 146135
              case pos =>
                have hir : i = (146134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146134
              case neg =>
                have hir : i = (146135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146135
          case neg =>
            by_cases h : i.val < 146138
            case pos =>
              by_cases h : i.val < 146137
              case pos =>
                have hir : i = (146136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146136
              case neg =>
                have hir : i = (146137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146137
            case neg =>
              by_cases h : i.val < 146139
              case pos =>
                have hir : i = (146138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146138
              case neg =>
                have hir : i = (146139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I124

/-- The complete scalar relation interval [146140,146240). -/
theorem I125 (i : Fin 149155) (hlo : 146140 ≤ i.val) (hhi : i.val < 146240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 146190
  case pos =>
    by_cases h : i.val < 146165
    case pos =>
      by_cases h : i.val < 146152
      case pos =>
        by_cases h : i.val < 146146
        case pos =>
          by_cases h : i.val < 146143
          case pos =>
            by_cases h : i.val < 146141
            case pos =>
              have hir : i = (146140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146140
            case neg =>
              by_cases h : i.val < 146142
              case pos =>
                have hir : i = (146141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146141
              case neg =>
                have hir : i = (146142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146142
          case neg =>
            by_cases h : i.val < 146144
            case pos =>
              have hir : i = (146143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146143
            case neg =>
              by_cases h : i.val < 146145
              case pos =>
                have hir : i = (146144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146144
              case neg =>
                have hir : i = (146145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146145
        case neg =>
          by_cases h : i.val < 146149
          case pos =>
            by_cases h : i.val < 146147
            case pos =>
              have hir : i = (146146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146146
            case neg =>
              by_cases h : i.val < 146148
              case pos =>
                have hir : i = (146147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146147
              case neg =>
                have hir : i = (146148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146148
          case neg =>
            by_cases h : i.val < 146150
            case pos =>
              have hir : i = (146149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146149
            case neg =>
              by_cases h : i.val < 146151
              case pos =>
                have hir : i = (146150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146150
              case neg =>
                have hir : i = (146151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146151
      case neg =>
        by_cases h : i.val < 146158
        case pos =>
          by_cases h : i.val < 146155
          case pos =>
            by_cases h : i.val < 146153
            case pos =>
              have hir : i = (146152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146152
            case neg =>
              by_cases h : i.val < 146154
              case pos =>
                have hir : i = (146153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146153
              case neg =>
                have hir : i = (146154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146154
          case neg =>
            by_cases h : i.val < 146156
            case pos =>
              have hir : i = (146155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146155
            case neg =>
              by_cases h : i.val < 146157
              case pos =>
                have hir : i = (146156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146156
              case neg =>
                have hir : i = (146157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146157
        case neg =>
          by_cases h : i.val < 146161
          case pos =>
            by_cases h : i.val < 146159
            case pos =>
              have hir : i = (146158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146158
            case neg =>
              by_cases h : i.val < 146160
              case pos =>
                have hir : i = (146159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146159
              case neg =>
                have hir : i = (146160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146160
          case neg =>
            by_cases h : i.val < 146163
            case pos =>
              by_cases h : i.val < 146162
              case pos =>
                have hir : i = (146161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146161
              case neg =>
                have hir : i = (146162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146162
            case neg =>
              by_cases h : i.val < 146164
              case pos =>
                have hir : i = (146163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146163
              case neg =>
                have hir : i = (146164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146164
    case neg =>
      by_cases h : i.val < 146177
      case pos =>
        by_cases h : i.val < 146171
        case pos =>
          by_cases h : i.val < 146168
          case pos =>
            by_cases h : i.val < 146166
            case pos =>
              have hir : i = (146165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146165
            case neg =>
              by_cases h : i.val < 146167
              case pos =>
                have hir : i = (146166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146166
              case neg =>
                have hir : i = (146167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146167
          case neg =>
            by_cases h : i.val < 146169
            case pos =>
              have hir : i = (146168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146168
            case neg =>
              by_cases h : i.val < 146170
              case pos =>
                have hir : i = (146169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146169
              case neg =>
                have hir : i = (146170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146170
        case neg =>
          by_cases h : i.val < 146174
          case pos =>
            by_cases h : i.val < 146172
            case pos =>
              have hir : i = (146171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146171
            case neg =>
              by_cases h : i.val < 146173
              case pos =>
                have hir : i = (146172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146172
              case neg =>
                have hir : i = (146173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146173
          case neg =>
            by_cases h : i.val < 146175
            case pos =>
              have hir : i = (146174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146174
            case neg =>
              by_cases h : i.val < 146176
              case pos =>
                have hir : i = (146175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146175
              case neg =>
                have hir : i = (146176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146176
      case neg =>
        by_cases h : i.val < 146183
        case pos =>
          by_cases h : i.val < 146180
          case pos =>
            by_cases h : i.val < 146178
            case pos =>
              have hir : i = (146177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146177
            case neg =>
              by_cases h : i.val < 146179
              case pos =>
                have hir : i = (146178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146178
              case neg =>
                have hir : i = (146179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146179
          case neg =>
            by_cases h : i.val < 146181
            case pos =>
              have hir : i = (146180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146180
            case neg =>
              by_cases h : i.val < 146182
              case pos =>
                have hir : i = (146181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146181
              case neg =>
                have hir : i = (146182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146182
        case neg =>
          by_cases h : i.val < 146186
          case pos =>
            by_cases h : i.val < 146184
            case pos =>
              have hir : i = (146183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146183
            case neg =>
              by_cases h : i.val < 146185
              case pos =>
                have hir : i = (146184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146184
              case neg =>
                have hir : i = (146185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146185
          case neg =>
            by_cases h : i.val < 146188
            case pos =>
              by_cases h : i.val < 146187
              case pos =>
                have hir : i = (146186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146186
              case neg =>
                have hir : i = (146187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146187
            case neg =>
              by_cases h : i.val < 146189
              case pos =>
                have hir : i = (146188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146188
              case neg =>
                have hir : i = (146189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146189
  case neg =>
    by_cases h : i.val < 146215
    case pos =>
      by_cases h : i.val < 146202
      case pos =>
        by_cases h : i.val < 146196
        case pos =>
          by_cases h : i.val < 146193
          case pos =>
            by_cases h : i.val < 146191
            case pos =>
              have hir : i = (146190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146190
            case neg =>
              by_cases h : i.val < 146192
              case pos =>
                have hir : i = (146191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146191
              case neg =>
                have hir : i = (146192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146192
          case neg =>
            by_cases h : i.val < 146194
            case pos =>
              have hir : i = (146193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146193
            case neg =>
              by_cases h : i.val < 146195
              case pos =>
                have hir : i = (146194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146194
              case neg =>
                have hir : i = (146195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146195
        case neg =>
          by_cases h : i.val < 146199
          case pos =>
            by_cases h : i.val < 146197
            case pos =>
              have hir : i = (146196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146196
            case neg =>
              by_cases h : i.val < 146198
              case pos =>
                have hir : i = (146197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146197
              case neg =>
                have hir : i = (146198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146198
          case neg =>
            by_cases h : i.val < 146200
            case pos =>
              have hir : i = (146199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146199
            case neg =>
              by_cases h : i.val < 146201
              case pos =>
                have hir : i = (146200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146200
              case neg =>
                have hir : i = (146201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146201
      case neg =>
        by_cases h : i.val < 146208
        case pos =>
          by_cases h : i.val < 146205
          case pos =>
            by_cases h : i.val < 146203
            case pos =>
              have hir : i = (146202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146202
            case neg =>
              by_cases h : i.val < 146204
              case pos =>
                have hir : i = (146203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146203
              case neg =>
                have hir : i = (146204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146204
          case neg =>
            by_cases h : i.val < 146206
            case pos =>
              have hir : i = (146205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146205
            case neg =>
              by_cases h : i.val < 146207
              case pos =>
                have hir : i = (146206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146206
              case neg =>
                have hir : i = (146207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146207
        case neg =>
          by_cases h : i.val < 146211
          case pos =>
            by_cases h : i.val < 146209
            case pos =>
              have hir : i = (146208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146208
            case neg =>
              by_cases h : i.val < 146210
              case pos =>
                have hir : i = (146209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146209
              case neg =>
                have hir : i = (146210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146210
          case neg =>
            by_cases h : i.val < 146213
            case pos =>
              by_cases h : i.val < 146212
              case pos =>
                have hir : i = (146211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146211
              case neg =>
                have hir : i = (146212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146212
            case neg =>
              by_cases h : i.val < 146214
              case pos =>
                have hir : i = (146213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146213
              case neg =>
                have hir : i = (146214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146214
    case neg =>
      by_cases h : i.val < 146227
      case pos =>
        by_cases h : i.val < 146221
        case pos =>
          by_cases h : i.val < 146218
          case pos =>
            by_cases h : i.val < 146216
            case pos =>
              have hir : i = (146215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146215
            case neg =>
              by_cases h : i.val < 146217
              case pos =>
                have hir : i = (146216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146216
              case neg =>
                have hir : i = (146217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146217
          case neg =>
            by_cases h : i.val < 146219
            case pos =>
              have hir : i = (146218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146218
            case neg =>
              by_cases h : i.val < 146220
              case pos =>
                have hir : i = (146219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146219
              case neg =>
                have hir : i = (146220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146220
        case neg =>
          by_cases h : i.val < 146224
          case pos =>
            by_cases h : i.val < 146222
            case pos =>
              have hir : i = (146221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146221
            case neg =>
              by_cases h : i.val < 146223
              case pos =>
                have hir : i = (146222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146222
              case neg =>
                have hir : i = (146223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146223
          case neg =>
            by_cases h : i.val < 146225
            case pos =>
              have hir : i = (146224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146224
            case neg =>
              by_cases h : i.val < 146226
              case pos =>
                have hir : i = (146225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146225
              case neg =>
                have hir : i = (146226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146226
      case neg =>
        by_cases h : i.val < 146233
        case pos =>
          by_cases h : i.val < 146230
          case pos =>
            by_cases h : i.val < 146228
            case pos =>
              have hir : i = (146227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146227
            case neg =>
              by_cases h : i.val < 146229
              case pos =>
                have hir : i = (146228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146228
              case neg =>
                have hir : i = (146229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146229
          case neg =>
            by_cases h : i.val < 146231
            case pos =>
              have hir : i = (146230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146230
            case neg =>
              by_cases h : i.val < 146232
              case pos =>
                have hir : i = (146231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146231
              case neg =>
                have hir : i = (146232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146232
        case neg =>
          by_cases h : i.val < 146236
          case pos =>
            by_cases h : i.val < 146234
            case pos =>
              have hir : i = (146233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146233
            case neg =>
              by_cases h : i.val < 146235
              case pos =>
                have hir : i = (146234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146234
              case neg =>
                have hir : i = (146235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146235
          case neg =>
            by_cases h : i.val < 146238
            case pos =>
              by_cases h : i.val < 146237
              case pos =>
                have hir : i = (146236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146236
              case neg =>
                have hir : i = (146237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146237
            case neg =>
              by_cases h : i.val < 146239
              case pos =>
                have hir : i = (146238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146238
              case neg =>
                have hir : i = (146239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I125

/-- The complete scalar relation interval [146240,146340). -/
theorem I126 (i : Fin 149155) (hlo : 146240 ≤ i.val) (hhi : i.val < 146340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 146290
  case pos =>
    by_cases h : i.val < 146265
    case pos =>
      by_cases h : i.val < 146252
      case pos =>
        by_cases h : i.val < 146246
        case pos =>
          by_cases h : i.val < 146243
          case pos =>
            by_cases h : i.val < 146241
            case pos =>
              have hir : i = (146240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146240
            case neg =>
              by_cases h : i.val < 146242
              case pos =>
                have hir : i = (146241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146241
              case neg =>
                have hir : i = (146242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146242
          case neg =>
            by_cases h : i.val < 146244
            case pos =>
              have hir : i = (146243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146243
            case neg =>
              by_cases h : i.val < 146245
              case pos =>
                have hir : i = (146244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146244
              case neg =>
                have hir : i = (146245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146245
        case neg =>
          by_cases h : i.val < 146249
          case pos =>
            by_cases h : i.val < 146247
            case pos =>
              have hir : i = (146246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146246
            case neg =>
              by_cases h : i.val < 146248
              case pos =>
                have hir : i = (146247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146247
              case neg =>
                have hir : i = (146248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146248
          case neg =>
            by_cases h : i.val < 146250
            case pos =>
              have hir : i = (146249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146249
            case neg =>
              by_cases h : i.val < 146251
              case pos =>
                have hir : i = (146250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146250
              case neg =>
                have hir : i = (146251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146251
      case neg =>
        by_cases h : i.val < 146258
        case pos =>
          by_cases h : i.val < 146255
          case pos =>
            by_cases h : i.val < 146253
            case pos =>
              have hir : i = (146252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146252
            case neg =>
              by_cases h : i.val < 146254
              case pos =>
                have hir : i = (146253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146253
              case neg =>
                have hir : i = (146254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146254
          case neg =>
            by_cases h : i.val < 146256
            case pos =>
              have hir : i = (146255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146255
            case neg =>
              by_cases h : i.val < 146257
              case pos =>
                have hir : i = (146256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146256
              case neg =>
                have hir : i = (146257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146257
        case neg =>
          by_cases h : i.val < 146261
          case pos =>
            by_cases h : i.val < 146259
            case pos =>
              have hir : i = (146258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146258
            case neg =>
              by_cases h : i.val < 146260
              case pos =>
                have hir : i = (146259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146259
              case neg =>
                have hir : i = (146260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146260
          case neg =>
            by_cases h : i.val < 146263
            case pos =>
              by_cases h : i.val < 146262
              case pos =>
                have hir : i = (146261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146261
              case neg =>
                have hir : i = (146262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146262
            case neg =>
              by_cases h : i.val < 146264
              case pos =>
                have hir : i = (146263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146263
              case neg =>
                have hir : i = (146264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146264
    case neg =>
      by_cases h : i.val < 146277
      case pos =>
        by_cases h : i.val < 146271
        case pos =>
          by_cases h : i.val < 146268
          case pos =>
            by_cases h : i.val < 146266
            case pos =>
              have hir : i = (146265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146265
            case neg =>
              by_cases h : i.val < 146267
              case pos =>
                have hir : i = (146266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146266
              case neg =>
                have hir : i = (146267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146267
          case neg =>
            by_cases h : i.val < 146269
            case pos =>
              have hir : i = (146268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146268
            case neg =>
              by_cases h : i.val < 146270
              case pos =>
                have hir : i = (146269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146269
              case neg =>
                have hir : i = (146270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146270
        case neg =>
          by_cases h : i.val < 146274
          case pos =>
            by_cases h : i.val < 146272
            case pos =>
              have hir : i = (146271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146271
            case neg =>
              by_cases h : i.val < 146273
              case pos =>
                have hir : i = (146272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146272
              case neg =>
                have hir : i = (146273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146273
          case neg =>
            by_cases h : i.val < 146275
            case pos =>
              have hir : i = (146274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146274
            case neg =>
              by_cases h : i.val < 146276
              case pos =>
                have hir : i = (146275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146275
              case neg =>
                have hir : i = (146276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146276
      case neg =>
        by_cases h : i.val < 146283
        case pos =>
          by_cases h : i.val < 146280
          case pos =>
            by_cases h : i.val < 146278
            case pos =>
              have hir : i = (146277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146277
            case neg =>
              by_cases h : i.val < 146279
              case pos =>
                have hir : i = (146278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146278
              case neg =>
                have hir : i = (146279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146279
          case neg =>
            by_cases h : i.val < 146281
            case pos =>
              have hir : i = (146280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146280
            case neg =>
              by_cases h : i.val < 146282
              case pos =>
                have hir : i = (146281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146281
              case neg =>
                have hir : i = (146282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146282
        case neg =>
          by_cases h : i.val < 146286
          case pos =>
            by_cases h : i.val < 146284
            case pos =>
              have hir : i = (146283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146283
            case neg =>
              by_cases h : i.val < 146285
              case pos =>
                have hir : i = (146284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146284
              case neg =>
                have hir : i = (146285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146285
          case neg =>
            by_cases h : i.val < 146288
            case pos =>
              by_cases h : i.val < 146287
              case pos =>
                have hir : i = (146286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146286
              case neg =>
                have hir : i = (146287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146287
            case neg =>
              by_cases h : i.val < 146289
              case pos =>
                have hir : i = (146288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146288
              case neg =>
                have hir : i = (146289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146289
  case neg =>
    by_cases h : i.val < 146315
    case pos =>
      by_cases h : i.val < 146302
      case pos =>
        by_cases h : i.val < 146296
        case pos =>
          by_cases h : i.val < 146293
          case pos =>
            by_cases h : i.val < 146291
            case pos =>
              have hir : i = (146290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146290
            case neg =>
              by_cases h : i.val < 146292
              case pos =>
                have hir : i = (146291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146291
              case neg =>
                have hir : i = (146292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146292
          case neg =>
            by_cases h : i.val < 146294
            case pos =>
              have hir : i = (146293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146293
            case neg =>
              by_cases h : i.val < 146295
              case pos =>
                have hir : i = (146294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146294
              case neg =>
                have hir : i = (146295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146295
        case neg =>
          by_cases h : i.val < 146299
          case pos =>
            by_cases h : i.val < 146297
            case pos =>
              have hir : i = (146296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146296
            case neg =>
              by_cases h : i.val < 146298
              case pos =>
                have hir : i = (146297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146297
              case neg =>
                have hir : i = (146298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146298
          case neg =>
            by_cases h : i.val < 146300
            case pos =>
              have hir : i = (146299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146299
            case neg =>
              by_cases h : i.val < 146301
              case pos =>
                have hir : i = (146300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146300
              case neg =>
                have hir : i = (146301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146301
      case neg =>
        by_cases h : i.val < 146308
        case pos =>
          by_cases h : i.val < 146305
          case pos =>
            by_cases h : i.val < 146303
            case pos =>
              have hir : i = (146302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146302
            case neg =>
              by_cases h : i.val < 146304
              case pos =>
                have hir : i = (146303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146303
              case neg =>
                have hir : i = (146304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146304
          case neg =>
            by_cases h : i.val < 146306
            case pos =>
              have hir : i = (146305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146305
            case neg =>
              by_cases h : i.val < 146307
              case pos =>
                have hir : i = (146306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146306
              case neg =>
                have hir : i = (146307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146307
        case neg =>
          by_cases h : i.val < 146311
          case pos =>
            by_cases h : i.val < 146309
            case pos =>
              have hir : i = (146308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146308
            case neg =>
              by_cases h : i.val < 146310
              case pos =>
                have hir : i = (146309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146309
              case neg =>
                have hir : i = (146310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146310
          case neg =>
            by_cases h : i.val < 146313
            case pos =>
              by_cases h : i.val < 146312
              case pos =>
                have hir : i = (146311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146311
              case neg =>
                have hir : i = (146312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146312
            case neg =>
              by_cases h : i.val < 146314
              case pos =>
                have hir : i = (146313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146313
              case neg =>
                have hir : i = (146314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146314
    case neg =>
      by_cases h : i.val < 146327
      case pos =>
        by_cases h : i.val < 146321
        case pos =>
          by_cases h : i.val < 146318
          case pos =>
            by_cases h : i.val < 146316
            case pos =>
              have hir : i = (146315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146315
            case neg =>
              by_cases h : i.val < 146317
              case pos =>
                have hir : i = (146316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146316
              case neg =>
                have hir : i = (146317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146317
          case neg =>
            by_cases h : i.val < 146319
            case pos =>
              have hir : i = (146318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146318
            case neg =>
              by_cases h : i.val < 146320
              case pos =>
                have hir : i = (146319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146319
              case neg =>
                have hir : i = (146320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146320
        case neg =>
          by_cases h : i.val < 146324
          case pos =>
            by_cases h : i.val < 146322
            case pos =>
              have hir : i = (146321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146321
            case neg =>
              by_cases h : i.val < 146323
              case pos =>
                have hir : i = (146322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146322
              case neg =>
                have hir : i = (146323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146323
          case neg =>
            by_cases h : i.val < 146325
            case pos =>
              have hir : i = (146324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146324
            case neg =>
              by_cases h : i.val < 146326
              case pos =>
                have hir : i = (146325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146325
              case neg =>
                have hir : i = (146326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146326
      case neg =>
        by_cases h : i.val < 146333
        case pos =>
          by_cases h : i.val < 146330
          case pos =>
            by_cases h : i.val < 146328
            case pos =>
              have hir : i = (146327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146327
            case neg =>
              by_cases h : i.val < 146329
              case pos =>
                have hir : i = (146328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146328
              case neg =>
                have hir : i = (146329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146329
          case neg =>
            by_cases h : i.val < 146331
            case pos =>
              have hir : i = (146330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146330
            case neg =>
              by_cases h : i.val < 146332
              case pos =>
                have hir : i = (146331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146331
              case neg =>
                have hir : i = (146332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146332
        case neg =>
          by_cases h : i.val < 146336
          case pos =>
            by_cases h : i.val < 146334
            case pos =>
              have hir : i = (146333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146333
            case neg =>
              by_cases h : i.val < 146335
              case pos =>
                have hir : i = (146334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146334
              case neg =>
                have hir : i = (146335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146335
          case neg =>
            by_cases h : i.val < 146338
            case pos =>
              by_cases h : i.val < 146337
              case pos =>
                have hir : i = (146336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146336
              case neg =>
                have hir : i = (146337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146337
            case neg =>
              by_cases h : i.val < 146339
              case pos =>
                have hir : i = (146338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146338
              case neg =>
                have hir : i = (146339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I126

/-- The complete scalar relation interval [146340,146440). -/
theorem I127 (i : Fin 149155) (hlo : 146340 ≤ i.val) (hhi : i.val < 146440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 146390
  case pos =>
    by_cases h : i.val < 146365
    case pos =>
      by_cases h : i.val < 146352
      case pos =>
        by_cases h : i.val < 146346
        case pos =>
          by_cases h : i.val < 146343
          case pos =>
            by_cases h : i.val < 146341
            case pos =>
              have hir : i = (146340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146340
            case neg =>
              by_cases h : i.val < 146342
              case pos =>
                have hir : i = (146341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146341
              case neg =>
                have hir : i = (146342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146342
          case neg =>
            by_cases h : i.val < 146344
            case pos =>
              have hir : i = (146343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146343
            case neg =>
              by_cases h : i.val < 146345
              case pos =>
                have hir : i = (146344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146344
              case neg =>
                have hir : i = (146345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146345
        case neg =>
          by_cases h : i.val < 146349
          case pos =>
            by_cases h : i.val < 146347
            case pos =>
              have hir : i = (146346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146346
            case neg =>
              by_cases h : i.val < 146348
              case pos =>
                have hir : i = (146347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146347
              case neg =>
                have hir : i = (146348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146348
          case neg =>
            by_cases h : i.val < 146350
            case pos =>
              have hir : i = (146349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146349
            case neg =>
              by_cases h : i.val < 146351
              case pos =>
                have hir : i = (146350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146350
              case neg =>
                have hir : i = (146351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146351
      case neg =>
        by_cases h : i.val < 146358
        case pos =>
          by_cases h : i.val < 146355
          case pos =>
            by_cases h : i.val < 146353
            case pos =>
              have hir : i = (146352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146352
            case neg =>
              by_cases h : i.val < 146354
              case pos =>
                have hir : i = (146353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146353
              case neg =>
                have hir : i = (146354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146354
          case neg =>
            by_cases h : i.val < 146356
            case pos =>
              have hir : i = (146355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146355
            case neg =>
              by_cases h : i.val < 146357
              case pos =>
                have hir : i = (146356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146356
              case neg =>
                have hir : i = (146357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146357
        case neg =>
          by_cases h : i.val < 146361
          case pos =>
            by_cases h : i.val < 146359
            case pos =>
              have hir : i = (146358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146358
            case neg =>
              by_cases h : i.val < 146360
              case pos =>
                have hir : i = (146359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146359
              case neg =>
                have hir : i = (146360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146360
          case neg =>
            by_cases h : i.val < 146363
            case pos =>
              by_cases h : i.val < 146362
              case pos =>
                have hir : i = (146361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146361
              case neg =>
                have hir : i = (146362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146362
            case neg =>
              by_cases h : i.val < 146364
              case pos =>
                have hir : i = (146363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146363
              case neg =>
                have hir : i = (146364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146364
    case neg =>
      by_cases h : i.val < 146377
      case pos =>
        by_cases h : i.val < 146371
        case pos =>
          by_cases h : i.val < 146368
          case pos =>
            by_cases h : i.val < 146366
            case pos =>
              have hir : i = (146365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146365
            case neg =>
              by_cases h : i.val < 146367
              case pos =>
                have hir : i = (146366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146366
              case neg =>
                have hir : i = (146367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146367
          case neg =>
            by_cases h : i.val < 146369
            case pos =>
              have hir : i = (146368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146368
            case neg =>
              by_cases h : i.val < 146370
              case pos =>
                have hir : i = (146369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146369
              case neg =>
                have hir : i = (146370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146370
        case neg =>
          by_cases h : i.val < 146374
          case pos =>
            by_cases h : i.val < 146372
            case pos =>
              have hir : i = (146371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146371
            case neg =>
              by_cases h : i.val < 146373
              case pos =>
                have hir : i = (146372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146372
              case neg =>
                have hir : i = (146373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146373
          case neg =>
            by_cases h : i.val < 146375
            case pos =>
              have hir : i = (146374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146374
            case neg =>
              by_cases h : i.val < 146376
              case pos =>
                have hir : i = (146375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146375
              case neg =>
                have hir : i = (146376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146376
      case neg =>
        by_cases h : i.val < 146383
        case pos =>
          by_cases h : i.val < 146380
          case pos =>
            by_cases h : i.val < 146378
            case pos =>
              have hir : i = (146377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146377
            case neg =>
              by_cases h : i.val < 146379
              case pos =>
                have hir : i = (146378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146378
              case neg =>
                have hir : i = (146379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146379
          case neg =>
            by_cases h : i.val < 146381
            case pos =>
              have hir : i = (146380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146380
            case neg =>
              by_cases h : i.val < 146382
              case pos =>
                have hir : i = (146381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146381
              case neg =>
                have hir : i = (146382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146382
        case neg =>
          by_cases h : i.val < 146386
          case pos =>
            by_cases h : i.val < 146384
            case pos =>
              have hir : i = (146383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146383
            case neg =>
              by_cases h : i.val < 146385
              case pos =>
                have hir : i = (146384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146384
              case neg =>
                have hir : i = (146385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146385
          case neg =>
            by_cases h : i.val < 146388
            case pos =>
              by_cases h : i.val < 146387
              case pos =>
                have hir : i = (146386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146386
              case neg =>
                have hir : i = (146387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146387
            case neg =>
              by_cases h : i.val < 146389
              case pos =>
                have hir : i = (146388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146388
              case neg =>
                have hir : i = (146389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146389
  case neg =>
    by_cases h : i.val < 146415
    case pos =>
      by_cases h : i.val < 146402
      case pos =>
        by_cases h : i.val < 146396
        case pos =>
          by_cases h : i.val < 146393
          case pos =>
            by_cases h : i.val < 146391
            case pos =>
              have hir : i = (146390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146390
            case neg =>
              by_cases h : i.val < 146392
              case pos =>
                have hir : i = (146391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146391
              case neg =>
                have hir : i = (146392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146392
          case neg =>
            by_cases h : i.val < 146394
            case pos =>
              have hir : i = (146393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146393
            case neg =>
              by_cases h : i.val < 146395
              case pos =>
                have hir : i = (146394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146394
              case neg =>
                have hir : i = (146395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146395
        case neg =>
          by_cases h : i.val < 146399
          case pos =>
            by_cases h : i.val < 146397
            case pos =>
              have hir : i = (146396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146396
            case neg =>
              by_cases h : i.val < 146398
              case pos =>
                have hir : i = (146397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146397
              case neg =>
                have hir : i = (146398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146398
          case neg =>
            by_cases h : i.val < 146400
            case pos =>
              have hir : i = (146399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146399
            case neg =>
              by_cases h : i.val < 146401
              case pos =>
                have hir : i = (146400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146400
              case neg =>
                have hir : i = (146401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146401
      case neg =>
        by_cases h : i.val < 146408
        case pos =>
          by_cases h : i.val < 146405
          case pos =>
            by_cases h : i.val < 146403
            case pos =>
              have hir : i = (146402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146402
            case neg =>
              by_cases h : i.val < 146404
              case pos =>
                have hir : i = (146403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146403
              case neg =>
                have hir : i = (146404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146404
          case neg =>
            by_cases h : i.val < 146406
            case pos =>
              have hir : i = (146405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146405
            case neg =>
              by_cases h : i.val < 146407
              case pos =>
                have hir : i = (146406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146406
              case neg =>
                have hir : i = (146407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146407
        case neg =>
          by_cases h : i.val < 146411
          case pos =>
            by_cases h : i.val < 146409
            case pos =>
              have hir : i = (146408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146408
            case neg =>
              by_cases h : i.val < 146410
              case pos =>
                have hir : i = (146409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146409
              case neg =>
                have hir : i = (146410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146410
          case neg =>
            by_cases h : i.val < 146413
            case pos =>
              by_cases h : i.val < 146412
              case pos =>
                have hir : i = (146411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146411
              case neg =>
                have hir : i = (146412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146412
            case neg =>
              by_cases h : i.val < 146414
              case pos =>
                have hir : i = (146413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146413
              case neg =>
                have hir : i = (146414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146414
    case neg =>
      by_cases h : i.val < 146427
      case pos =>
        by_cases h : i.val < 146421
        case pos =>
          by_cases h : i.val < 146418
          case pos =>
            by_cases h : i.val < 146416
            case pos =>
              have hir : i = (146415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146415
            case neg =>
              by_cases h : i.val < 146417
              case pos =>
                have hir : i = (146416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146416
              case neg =>
                have hir : i = (146417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146417
          case neg =>
            by_cases h : i.val < 146419
            case pos =>
              have hir : i = (146418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146418
            case neg =>
              by_cases h : i.val < 146420
              case pos =>
                have hir : i = (146419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146419
              case neg =>
                have hir : i = (146420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146420
        case neg =>
          by_cases h : i.val < 146424
          case pos =>
            by_cases h : i.val < 146422
            case pos =>
              have hir : i = (146421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146421
            case neg =>
              by_cases h : i.val < 146423
              case pos =>
                have hir : i = (146422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146422
              case neg =>
                have hir : i = (146423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146423
          case neg =>
            by_cases h : i.val < 146425
            case pos =>
              have hir : i = (146424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146424
            case neg =>
              by_cases h : i.val < 146426
              case pos =>
                have hir : i = (146425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146425
              case neg =>
                have hir : i = (146426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146426
      case neg =>
        by_cases h : i.val < 146433
        case pos =>
          by_cases h : i.val < 146430
          case pos =>
            by_cases h : i.val < 146428
            case pos =>
              have hir : i = (146427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146427
            case neg =>
              by_cases h : i.val < 146429
              case pos =>
                have hir : i = (146428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146428
              case neg =>
                have hir : i = (146429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146429
          case neg =>
            by_cases h : i.val < 146431
            case pos =>
              have hir : i = (146430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146430
            case neg =>
              by_cases h : i.val < 146432
              case pos =>
                have hir : i = (146431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146431
              case neg =>
                have hir : i = (146432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146432
        case neg =>
          by_cases h : i.val < 146436
          case pos =>
            by_cases h : i.val < 146434
            case pos =>
              have hir : i = (146433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146433
            case neg =>
              by_cases h : i.val < 146435
              case pos =>
                have hir : i = (146434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146434
              case neg =>
                have hir : i = (146435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146435
          case neg =>
            by_cases h : i.val < 146438
            case pos =>
              by_cases h : i.val < 146437
              case pos =>
                have hir : i = (146436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146436
              case neg =>
                have hir : i = (146437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146437
            case neg =>
              by_cases h : i.val < 146439
              case pos =>
                have hir : i = (146438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146438
              case neg =>
                have hir : i = (146439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I127

/-- The complete scalar relation interval [146440,146540). -/
theorem I128 (i : Fin 149155) (hlo : 146440 ≤ i.val) (hhi : i.val < 146540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 146490
  case pos =>
    by_cases h : i.val < 146465
    case pos =>
      by_cases h : i.val < 146452
      case pos =>
        by_cases h : i.val < 146446
        case pos =>
          by_cases h : i.val < 146443
          case pos =>
            by_cases h : i.val < 146441
            case pos =>
              have hir : i = (146440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146440
            case neg =>
              by_cases h : i.val < 146442
              case pos =>
                have hir : i = (146441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146441
              case neg =>
                have hir : i = (146442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146442
          case neg =>
            by_cases h : i.val < 146444
            case pos =>
              have hir : i = (146443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146443
            case neg =>
              by_cases h : i.val < 146445
              case pos =>
                have hir : i = (146444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146444
              case neg =>
                have hir : i = (146445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146445
        case neg =>
          by_cases h : i.val < 146449
          case pos =>
            by_cases h : i.val < 146447
            case pos =>
              have hir : i = (146446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146446
            case neg =>
              by_cases h : i.val < 146448
              case pos =>
                have hir : i = (146447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146447
              case neg =>
                have hir : i = (146448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146448
          case neg =>
            by_cases h : i.val < 146450
            case pos =>
              have hir : i = (146449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146449
            case neg =>
              by_cases h : i.val < 146451
              case pos =>
                have hir : i = (146450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146450
              case neg =>
                have hir : i = (146451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146451
      case neg =>
        by_cases h : i.val < 146458
        case pos =>
          by_cases h : i.val < 146455
          case pos =>
            by_cases h : i.val < 146453
            case pos =>
              have hir : i = (146452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146452
            case neg =>
              by_cases h : i.val < 146454
              case pos =>
                have hir : i = (146453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146453
              case neg =>
                have hir : i = (146454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146454
          case neg =>
            by_cases h : i.val < 146456
            case pos =>
              have hir : i = (146455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146455
            case neg =>
              by_cases h : i.val < 146457
              case pos =>
                have hir : i = (146456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146456
              case neg =>
                have hir : i = (146457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146457
        case neg =>
          by_cases h : i.val < 146461
          case pos =>
            by_cases h : i.val < 146459
            case pos =>
              have hir : i = (146458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146458
            case neg =>
              by_cases h : i.val < 146460
              case pos =>
                have hir : i = (146459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146459
              case neg =>
                have hir : i = (146460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146460
          case neg =>
            by_cases h : i.val < 146463
            case pos =>
              by_cases h : i.val < 146462
              case pos =>
                have hir : i = (146461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146461
              case neg =>
                have hir : i = (146462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146462
            case neg =>
              by_cases h : i.val < 146464
              case pos =>
                have hir : i = (146463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146463
              case neg =>
                have hir : i = (146464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146464
    case neg =>
      by_cases h : i.val < 146477
      case pos =>
        by_cases h : i.val < 146471
        case pos =>
          by_cases h : i.val < 146468
          case pos =>
            by_cases h : i.val < 146466
            case pos =>
              have hir : i = (146465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146465
            case neg =>
              by_cases h : i.val < 146467
              case pos =>
                have hir : i = (146466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146466
              case neg =>
                have hir : i = (146467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146467
          case neg =>
            by_cases h : i.val < 146469
            case pos =>
              have hir : i = (146468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146468
            case neg =>
              by_cases h : i.val < 146470
              case pos =>
                have hir : i = (146469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146469
              case neg =>
                have hir : i = (146470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146470
        case neg =>
          by_cases h : i.val < 146474
          case pos =>
            by_cases h : i.val < 146472
            case pos =>
              have hir : i = (146471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146471
            case neg =>
              by_cases h : i.val < 146473
              case pos =>
                have hir : i = (146472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146472
              case neg =>
                have hir : i = (146473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146473
          case neg =>
            by_cases h : i.val < 146475
            case pos =>
              have hir : i = (146474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146474
            case neg =>
              by_cases h : i.val < 146476
              case pos =>
                have hir : i = (146475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146475
              case neg =>
                have hir : i = (146476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146476
      case neg =>
        by_cases h : i.val < 146483
        case pos =>
          by_cases h : i.val < 146480
          case pos =>
            by_cases h : i.val < 146478
            case pos =>
              have hir : i = (146477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146477
            case neg =>
              by_cases h : i.val < 146479
              case pos =>
                have hir : i = (146478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146478
              case neg =>
                have hir : i = (146479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146479
          case neg =>
            by_cases h : i.val < 146481
            case pos =>
              have hir : i = (146480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146480
            case neg =>
              by_cases h : i.val < 146482
              case pos =>
                have hir : i = (146481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146481
              case neg =>
                have hir : i = (146482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146482
        case neg =>
          by_cases h : i.val < 146486
          case pos =>
            by_cases h : i.val < 146484
            case pos =>
              have hir : i = (146483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146483
            case neg =>
              by_cases h : i.val < 146485
              case pos =>
                have hir : i = (146484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146484
              case neg =>
                have hir : i = (146485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146485
          case neg =>
            by_cases h : i.val < 146488
            case pos =>
              by_cases h : i.val < 146487
              case pos =>
                have hir : i = (146486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146486
              case neg =>
                have hir : i = (146487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146487
            case neg =>
              by_cases h : i.val < 146489
              case pos =>
                have hir : i = (146488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146488
              case neg =>
                have hir : i = (146489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146489
  case neg =>
    by_cases h : i.val < 146515
    case pos =>
      by_cases h : i.val < 146502
      case pos =>
        by_cases h : i.val < 146496
        case pos =>
          by_cases h : i.val < 146493
          case pos =>
            by_cases h : i.val < 146491
            case pos =>
              have hir : i = (146490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146490
            case neg =>
              by_cases h : i.val < 146492
              case pos =>
                have hir : i = (146491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146491
              case neg =>
                have hir : i = (146492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146492
          case neg =>
            by_cases h : i.val < 146494
            case pos =>
              have hir : i = (146493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146493
            case neg =>
              by_cases h : i.val < 146495
              case pos =>
                have hir : i = (146494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146494
              case neg =>
                have hir : i = (146495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146495
        case neg =>
          by_cases h : i.val < 146499
          case pos =>
            by_cases h : i.val < 146497
            case pos =>
              have hir : i = (146496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146496
            case neg =>
              by_cases h : i.val < 146498
              case pos =>
                have hir : i = (146497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146497
              case neg =>
                have hir : i = (146498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146498
          case neg =>
            by_cases h : i.val < 146500
            case pos =>
              have hir : i = (146499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146499
            case neg =>
              by_cases h : i.val < 146501
              case pos =>
                have hir : i = (146500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146500
              case neg =>
                have hir : i = (146501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146501
      case neg =>
        by_cases h : i.val < 146508
        case pos =>
          by_cases h : i.val < 146505
          case pos =>
            by_cases h : i.val < 146503
            case pos =>
              have hir : i = (146502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146502
            case neg =>
              by_cases h : i.val < 146504
              case pos =>
                have hir : i = (146503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146503
              case neg =>
                have hir : i = (146504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146504
          case neg =>
            by_cases h : i.val < 146506
            case pos =>
              have hir : i = (146505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146505
            case neg =>
              by_cases h : i.val < 146507
              case pos =>
                have hir : i = (146506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146506
              case neg =>
                have hir : i = (146507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146507
        case neg =>
          by_cases h : i.val < 146511
          case pos =>
            by_cases h : i.val < 146509
            case pos =>
              have hir : i = (146508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146508
            case neg =>
              by_cases h : i.val < 146510
              case pos =>
                have hir : i = (146509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146509
              case neg =>
                have hir : i = (146510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146510
          case neg =>
            by_cases h : i.val < 146513
            case pos =>
              by_cases h : i.val < 146512
              case pos =>
                have hir : i = (146511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146511
              case neg =>
                have hir : i = (146512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146512
            case neg =>
              by_cases h : i.val < 146514
              case pos =>
                have hir : i = (146513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146513
              case neg =>
                have hir : i = (146514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146514
    case neg =>
      by_cases h : i.val < 146527
      case pos =>
        by_cases h : i.val < 146521
        case pos =>
          by_cases h : i.val < 146518
          case pos =>
            by_cases h : i.val < 146516
            case pos =>
              have hir : i = (146515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146515
            case neg =>
              by_cases h : i.val < 146517
              case pos =>
                have hir : i = (146516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146516
              case neg =>
                have hir : i = (146517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146517
          case neg =>
            by_cases h : i.val < 146519
            case pos =>
              have hir : i = (146518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146518
            case neg =>
              by_cases h : i.val < 146520
              case pos =>
                have hir : i = (146519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146519
              case neg =>
                have hir : i = (146520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146520
        case neg =>
          by_cases h : i.val < 146524
          case pos =>
            by_cases h : i.val < 146522
            case pos =>
              have hir : i = (146521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146521
            case neg =>
              by_cases h : i.val < 146523
              case pos =>
                have hir : i = (146522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146522
              case neg =>
                have hir : i = (146523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146523
          case neg =>
            by_cases h : i.val < 146525
            case pos =>
              have hir : i = (146524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146524
            case neg =>
              by_cases h : i.val < 146526
              case pos =>
                have hir : i = (146525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146525
              case neg =>
                have hir : i = (146526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146526
      case neg =>
        by_cases h : i.val < 146533
        case pos =>
          by_cases h : i.val < 146530
          case pos =>
            by_cases h : i.val < 146528
            case pos =>
              have hir : i = (146527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146527
            case neg =>
              by_cases h : i.val < 146529
              case pos =>
                have hir : i = (146528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146528
              case neg =>
                have hir : i = (146529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146529
          case neg =>
            by_cases h : i.val < 146531
            case pos =>
              have hir : i = (146530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146530
            case neg =>
              by_cases h : i.val < 146532
              case pos =>
                have hir : i = (146531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146531
              case neg =>
                have hir : i = (146532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146532
        case neg =>
          by_cases h : i.val < 146536
          case pos =>
            by_cases h : i.val < 146534
            case pos =>
              have hir : i = (146533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146533
            case neg =>
              by_cases h : i.val < 146535
              case pos =>
                have hir : i = (146534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146534
              case neg =>
                have hir : i = (146535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146535
          case neg =>
            by_cases h : i.val < 146538
            case pos =>
              by_cases h : i.val < 146537
              case pos =>
                have hir : i = (146536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146536
              case neg =>
                have hir : i = (146537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146537
            case neg =>
              by_cases h : i.val < 146539
              case pos =>
                have hir : i = (146538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146538
              case neg =>
                have hir : i = (146539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I128

/-- The complete scalar relation interval [146540,146640). -/
theorem I129 (i : Fin 149155) (hlo : 146540 ≤ i.val) (hhi : i.val < 146640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 146590
  case pos =>
    by_cases h : i.val < 146565
    case pos =>
      by_cases h : i.val < 146552
      case pos =>
        by_cases h : i.val < 146546
        case pos =>
          by_cases h : i.val < 146543
          case pos =>
            by_cases h : i.val < 146541
            case pos =>
              have hir : i = (146540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146540
            case neg =>
              by_cases h : i.val < 146542
              case pos =>
                have hir : i = (146541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146541
              case neg =>
                have hir : i = (146542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146542
          case neg =>
            by_cases h : i.val < 146544
            case pos =>
              have hir : i = (146543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146543
            case neg =>
              by_cases h : i.val < 146545
              case pos =>
                have hir : i = (146544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146544
              case neg =>
                have hir : i = (146545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146545
        case neg =>
          by_cases h : i.val < 146549
          case pos =>
            by_cases h : i.val < 146547
            case pos =>
              have hir : i = (146546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146546
            case neg =>
              by_cases h : i.val < 146548
              case pos =>
                have hir : i = (146547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146547
              case neg =>
                have hir : i = (146548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146548
          case neg =>
            by_cases h : i.val < 146550
            case pos =>
              have hir : i = (146549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146549
            case neg =>
              by_cases h : i.val < 146551
              case pos =>
                have hir : i = (146550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146550
              case neg =>
                have hir : i = (146551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146551
      case neg =>
        by_cases h : i.val < 146558
        case pos =>
          by_cases h : i.val < 146555
          case pos =>
            by_cases h : i.val < 146553
            case pos =>
              have hir : i = (146552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146552
            case neg =>
              by_cases h : i.val < 146554
              case pos =>
                have hir : i = (146553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146553
              case neg =>
                have hir : i = (146554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146554
          case neg =>
            by_cases h : i.val < 146556
            case pos =>
              have hir : i = (146555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146555
            case neg =>
              by_cases h : i.val < 146557
              case pos =>
                have hir : i = (146556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146556
              case neg =>
                have hir : i = (146557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146557
        case neg =>
          by_cases h : i.val < 146561
          case pos =>
            by_cases h : i.val < 146559
            case pos =>
              have hir : i = (146558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146558
            case neg =>
              by_cases h : i.val < 146560
              case pos =>
                have hir : i = (146559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146559
              case neg =>
                have hir : i = (146560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146560
          case neg =>
            by_cases h : i.val < 146563
            case pos =>
              by_cases h : i.val < 146562
              case pos =>
                have hir : i = (146561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146561
              case neg =>
                have hir : i = (146562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146562
            case neg =>
              by_cases h : i.val < 146564
              case pos =>
                have hir : i = (146563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146563
              case neg =>
                have hir : i = (146564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146564
    case neg =>
      by_cases h : i.val < 146577
      case pos =>
        by_cases h : i.val < 146571
        case pos =>
          by_cases h : i.val < 146568
          case pos =>
            by_cases h : i.val < 146566
            case pos =>
              have hir : i = (146565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146565
            case neg =>
              by_cases h : i.val < 146567
              case pos =>
                have hir : i = (146566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146566
              case neg =>
                have hir : i = (146567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146567
          case neg =>
            by_cases h : i.val < 146569
            case pos =>
              have hir : i = (146568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146568
            case neg =>
              by_cases h : i.val < 146570
              case pos =>
                have hir : i = (146569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146569
              case neg =>
                have hir : i = (146570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146570
        case neg =>
          by_cases h : i.val < 146574
          case pos =>
            by_cases h : i.val < 146572
            case pos =>
              have hir : i = (146571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146571
            case neg =>
              by_cases h : i.val < 146573
              case pos =>
                have hir : i = (146572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146572
              case neg =>
                have hir : i = (146573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146573
          case neg =>
            by_cases h : i.val < 146575
            case pos =>
              have hir : i = (146574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146574
            case neg =>
              by_cases h : i.val < 146576
              case pos =>
                have hir : i = (146575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146575
              case neg =>
                have hir : i = (146576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146576
      case neg =>
        by_cases h : i.val < 146583
        case pos =>
          by_cases h : i.val < 146580
          case pos =>
            by_cases h : i.val < 146578
            case pos =>
              have hir : i = (146577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146577
            case neg =>
              by_cases h : i.val < 146579
              case pos =>
                have hir : i = (146578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146578
              case neg =>
                have hir : i = (146579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146579
          case neg =>
            by_cases h : i.val < 146581
            case pos =>
              have hir : i = (146580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146580
            case neg =>
              by_cases h : i.val < 146582
              case pos =>
                have hir : i = (146581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146581
              case neg =>
                have hir : i = (146582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146582
        case neg =>
          by_cases h : i.val < 146586
          case pos =>
            by_cases h : i.val < 146584
            case pos =>
              have hir : i = (146583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146583
            case neg =>
              by_cases h : i.val < 146585
              case pos =>
                have hir : i = (146584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146584
              case neg =>
                have hir : i = (146585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146585
          case neg =>
            by_cases h : i.val < 146588
            case pos =>
              by_cases h : i.val < 146587
              case pos =>
                have hir : i = (146586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146586
              case neg =>
                have hir : i = (146587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146587
            case neg =>
              by_cases h : i.val < 146589
              case pos =>
                have hir : i = (146588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146588
              case neg =>
                have hir : i = (146589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146589
  case neg =>
    by_cases h : i.val < 146615
    case pos =>
      by_cases h : i.val < 146602
      case pos =>
        by_cases h : i.val < 146596
        case pos =>
          by_cases h : i.val < 146593
          case pos =>
            by_cases h : i.val < 146591
            case pos =>
              have hir : i = (146590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146590
            case neg =>
              by_cases h : i.val < 146592
              case pos =>
                have hir : i = (146591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146591
              case neg =>
                have hir : i = (146592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146592
          case neg =>
            by_cases h : i.val < 146594
            case pos =>
              have hir : i = (146593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146593
            case neg =>
              by_cases h : i.val < 146595
              case pos =>
                have hir : i = (146594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146594
              case neg =>
                have hir : i = (146595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146595
        case neg =>
          by_cases h : i.val < 146599
          case pos =>
            by_cases h : i.val < 146597
            case pos =>
              have hir : i = (146596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146596
            case neg =>
              by_cases h : i.val < 146598
              case pos =>
                have hir : i = (146597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146597
              case neg =>
                have hir : i = (146598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146598
          case neg =>
            by_cases h : i.val < 146600
            case pos =>
              have hir : i = (146599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146599
            case neg =>
              by_cases h : i.val < 146601
              case pos =>
                have hir : i = (146600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146600
              case neg =>
                have hir : i = (146601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146601
      case neg =>
        by_cases h : i.val < 146608
        case pos =>
          by_cases h : i.val < 146605
          case pos =>
            by_cases h : i.val < 146603
            case pos =>
              have hir : i = (146602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146602
            case neg =>
              by_cases h : i.val < 146604
              case pos =>
                have hir : i = (146603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146603
              case neg =>
                have hir : i = (146604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146604
          case neg =>
            by_cases h : i.val < 146606
            case pos =>
              have hir : i = (146605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146605
            case neg =>
              by_cases h : i.val < 146607
              case pos =>
                have hir : i = (146606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146606
              case neg =>
                have hir : i = (146607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146607
        case neg =>
          by_cases h : i.val < 146611
          case pos =>
            by_cases h : i.val < 146609
            case pos =>
              have hir : i = (146608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146608
            case neg =>
              by_cases h : i.val < 146610
              case pos =>
                have hir : i = (146609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146609
              case neg =>
                have hir : i = (146610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146610
          case neg =>
            by_cases h : i.val < 146613
            case pos =>
              by_cases h : i.val < 146612
              case pos =>
                have hir : i = (146611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146611
              case neg =>
                have hir : i = (146612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146612
            case neg =>
              by_cases h : i.val < 146614
              case pos =>
                have hir : i = (146613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146613
              case neg =>
                have hir : i = (146614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146614
    case neg =>
      by_cases h : i.val < 146627
      case pos =>
        by_cases h : i.val < 146621
        case pos =>
          by_cases h : i.val < 146618
          case pos =>
            by_cases h : i.val < 146616
            case pos =>
              have hir : i = (146615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146615
            case neg =>
              by_cases h : i.val < 146617
              case pos =>
                have hir : i = (146616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146616
              case neg =>
                have hir : i = (146617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146617
          case neg =>
            by_cases h : i.val < 146619
            case pos =>
              have hir : i = (146618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146618
            case neg =>
              by_cases h : i.val < 146620
              case pos =>
                have hir : i = (146619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146619
              case neg =>
                have hir : i = (146620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146620
        case neg =>
          by_cases h : i.val < 146624
          case pos =>
            by_cases h : i.val < 146622
            case pos =>
              have hir : i = (146621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146621
            case neg =>
              by_cases h : i.val < 146623
              case pos =>
                have hir : i = (146622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146622
              case neg =>
                have hir : i = (146623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146623
          case neg =>
            by_cases h : i.val < 146625
            case pos =>
              have hir : i = (146624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146624
            case neg =>
              by_cases h : i.val < 146626
              case pos =>
                have hir : i = (146625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146625
              case neg =>
                have hir : i = (146626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146626
      case neg =>
        by_cases h : i.val < 146633
        case pos =>
          by_cases h : i.val < 146630
          case pos =>
            by_cases h : i.val < 146628
            case pos =>
              have hir : i = (146627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146627
            case neg =>
              by_cases h : i.val < 146629
              case pos =>
                have hir : i = (146628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146628
              case neg =>
                have hir : i = (146629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146629
          case neg =>
            by_cases h : i.val < 146631
            case pos =>
              have hir : i = (146630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146630
            case neg =>
              by_cases h : i.val < 146632
              case pos =>
                have hir : i = (146631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146631
              case neg =>
                have hir : i = (146632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146632
        case neg =>
          by_cases h : i.val < 146636
          case pos =>
            by_cases h : i.val < 146634
            case pos =>
              have hir : i = (146633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146633
            case neg =>
              by_cases h : i.val < 146635
              case pos =>
                have hir : i = (146634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146634
              case neg =>
                have hir : i = (146635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146635
          case neg =>
            by_cases h : i.val < 146638
            case pos =>
              by_cases h : i.val < 146637
              case pos =>
                have hir : i = (146636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146636
              case neg =>
                have hir : i = (146637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146637
            case neg =>
              by_cases h : i.val < 146639
              case pos =>
                have hir : i = (146638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146638
              case neg =>
                have hir : i = (146639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I129

end Elkies28.K28ScalarFactorization.Intervals
