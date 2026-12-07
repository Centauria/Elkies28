import ScalarRows.H109
import ScalarRows.H110
import ScalarRows.H111
import ScalarRows.H112
import ScalarRows.H113
import ScalarRows.H114
import ScalarRows.H115
import ScalarRows.H116
import ScalarRows.H117
import ScalarRows.H118
import ScalarRows.H119

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [144640,144740). -/
theorem I110 (i : Fin 149155) (hlo : 144640 ≤ i.val) (hhi : i.val < 144740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 144690
  case pos =>
    by_cases h : i.val < 144665
    case pos =>
      by_cases h : i.val < 144652
      case pos =>
        by_cases h : i.val < 144646
        case pos =>
          by_cases h : i.val < 144643
          case pos =>
            by_cases h : i.val < 144641
            case pos =>
              have hir : i = (144640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144640
            case neg =>
              by_cases h : i.val < 144642
              case pos =>
                have hir : i = (144641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144641
              case neg =>
                have hir : i = (144642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144642
          case neg =>
            by_cases h : i.val < 144644
            case pos =>
              have hir : i = (144643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144643
            case neg =>
              by_cases h : i.val < 144645
              case pos =>
                have hir : i = (144644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144644
              case neg =>
                have hir : i = (144645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144645
        case neg =>
          by_cases h : i.val < 144649
          case pos =>
            by_cases h : i.val < 144647
            case pos =>
              have hir : i = (144646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144646
            case neg =>
              by_cases h : i.val < 144648
              case pos =>
                have hir : i = (144647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144647
              case neg =>
                have hir : i = (144648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144648
          case neg =>
            by_cases h : i.val < 144650
            case pos =>
              have hir : i = (144649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144649
            case neg =>
              by_cases h : i.val < 144651
              case pos =>
                have hir : i = (144650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144650
              case neg =>
                have hir : i = (144651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144651
      case neg =>
        by_cases h : i.val < 144658
        case pos =>
          by_cases h : i.val < 144655
          case pos =>
            by_cases h : i.val < 144653
            case pos =>
              have hir : i = (144652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144652
            case neg =>
              by_cases h : i.val < 144654
              case pos =>
                have hir : i = (144653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144653
              case neg =>
                have hir : i = (144654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144654
          case neg =>
            by_cases h : i.val < 144656
            case pos =>
              have hir : i = (144655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144655
            case neg =>
              by_cases h : i.val < 144657
              case pos =>
                have hir : i = (144656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144656
              case neg =>
                have hir : i = (144657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144657
        case neg =>
          by_cases h : i.val < 144661
          case pos =>
            by_cases h : i.val < 144659
            case pos =>
              have hir : i = (144658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144658
            case neg =>
              by_cases h : i.val < 144660
              case pos =>
                have hir : i = (144659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144659
              case neg =>
                have hir : i = (144660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144660
          case neg =>
            by_cases h : i.val < 144663
            case pos =>
              by_cases h : i.val < 144662
              case pos =>
                have hir : i = (144661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144661
              case neg =>
                have hir : i = (144662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144662
            case neg =>
              by_cases h : i.val < 144664
              case pos =>
                have hir : i = (144663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144663
              case neg =>
                have hir : i = (144664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144664
    case neg =>
      by_cases h : i.val < 144677
      case pos =>
        by_cases h : i.val < 144671
        case pos =>
          by_cases h : i.val < 144668
          case pos =>
            by_cases h : i.val < 144666
            case pos =>
              have hir : i = (144665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144665
            case neg =>
              by_cases h : i.val < 144667
              case pos =>
                have hir : i = (144666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144666
              case neg =>
                have hir : i = (144667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144667
          case neg =>
            by_cases h : i.val < 144669
            case pos =>
              have hir : i = (144668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144668
            case neg =>
              by_cases h : i.val < 144670
              case pos =>
                have hir : i = (144669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144669
              case neg =>
                have hir : i = (144670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144670
        case neg =>
          by_cases h : i.val < 144674
          case pos =>
            by_cases h : i.val < 144672
            case pos =>
              have hir : i = (144671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144671
            case neg =>
              by_cases h : i.val < 144673
              case pos =>
                have hir : i = (144672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144672
              case neg =>
                have hir : i = (144673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144673
          case neg =>
            by_cases h : i.val < 144675
            case pos =>
              have hir : i = (144674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144674
            case neg =>
              by_cases h : i.val < 144676
              case pos =>
                have hir : i = (144675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144675
              case neg =>
                have hir : i = (144676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144676
      case neg =>
        by_cases h : i.val < 144683
        case pos =>
          by_cases h : i.val < 144680
          case pos =>
            by_cases h : i.val < 144678
            case pos =>
              have hir : i = (144677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144677
            case neg =>
              by_cases h : i.val < 144679
              case pos =>
                have hir : i = (144678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144678
              case neg =>
                have hir : i = (144679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144679
          case neg =>
            by_cases h : i.val < 144681
            case pos =>
              have hir : i = (144680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144680
            case neg =>
              by_cases h : i.val < 144682
              case pos =>
                have hir : i = (144681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144681
              case neg =>
                have hir : i = (144682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144682
        case neg =>
          by_cases h : i.val < 144686
          case pos =>
            by_cases h : i.val < 144684
            case pos =>
              have hir : i = (144683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144683
            case neg =>
              by_cases h : i.val < 144685
              case pos =>
                have hir : i = (144684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144684
              case neg =>
                have hir : i = (144685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144685
          case neg =>
            by_cases h : i.val < 144688
            case pos =>
              by_cases h : i.val < 144687
              case pos =>
                have hir : i = (144686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144686
              case neg =>
                have hir : i = (144687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144687
            case neg =>
              by_cases h : i.val < 144689
              case pos =>
                have hir : i = (144688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144688
              case neg =>
                have hir : i = (144689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144689
  case neg =>
    by_cases h : i.val < 144715
    case pos =>
      by_cases h : i.val < 144702
      case pos =>
        by_cases h : i.val < 144696
        case pos =>
          by_cases h : i.val < 144693
          case pos =>
            by_cases h : i.val < 144691
            case pos =>
              have hir : i = (144690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144690
            case neg =>
              by_cases h : i.val < 144692
              case pos =>
                have hir : i = (144691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144691
              case neg =>
                have hir : i = (144692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144692
          case neg =>
            by_cases h : i.val < 144694
            case pos =>
              have hir : i = (144693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144693
            case neg =>
              by_cases h : i.val < 144695
              case pos =>
                have hir : i = (144694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144694
              case neg =>
                have hir : i = (144695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144695
        case neg =>
          by_cases h : i.val < 144699
          case pos =>
            by_cases h : i.val < 144697
            case pos =>
              have hir : i = (144696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144696
            case neg =>
              by_cases h : i.val < 144698
              case pos =>
                have hir : i = (144697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144697
              case neg =>
                have hir : i = (144698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144698
          case neg =>
            by_cases h : i.val < 144700
            case pos =>
              have hir : i = (144699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144699
            case neg =>
              by_cases h : i.val < 144701
              case pos =>
                have hir : i = (144700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144700
              case neg =>
                have hir : i = (144701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144701
      case neg =>
        by_cases h : i.val < 144708
        case pos =>
          by_cases h : i.val < 144705
          case pos =>
            by_cases h : i.val < 144703
            case pos =>
              have hir : i = (144702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144702
            case neg =>
              by_cases h : i.val < 144704
              case pos =>
                have hir : i = (144703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144703
              case neg =>
                have hir : i = (144704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144704
          case neg =>
            by_cases h : i.val < 144706
            case pos =>
              have hir : i = (144705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144705
            case neg =>
              by_cases h : i.val < 144707
              case pos =>
                have hir : i = (144706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144706
              case neg =>
                have hir : i = (144707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144707
        case neg =>
          by_cases h : i.val < 144711
          case pos =>
            by_cases h : i.val < 144709
            case pos =>
              have hir : i = (144708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144708
            case neg =>
              by_cases h : i.val < 144710
              case pos =>
                have hir : i = (144709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144709
              case neg =>
                have hir : i = (144710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144710
          case neg =>
            by_cases h : i.val < 144713
            case pos =>
              by_cases h : i.val < 144712
              case pos =>
                have hir : i = (144711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144711
              case neg =>
                have hir : i = (144712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144712
            case neg =>
              by_cases h : i.val < 144714
              case pos =>
                have hir : i = (144713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144713
              case neg =>
                have hir : i = (144714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144714
    case neg =>
      by_cases h : i.val < 144727
      case pos =>
        by_cases h : i.val < 144721
        case pos =>
          by_cases h : i.val < 144718
          case pos =>
            by_cases h : i.val < 144716
            case pos =>
              have hir : i = (144715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144715
            case neg =>
              by_cases h : i.val < 144717
              case pos =>
                have hir : i = (144716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144716
              case neg =>
                have hir : i = (144717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144717
          case neg =>
            by_cases h : i.val < 144719
            case pos =>
              have hir : i = (144718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144718
            case neg =>
              by_cases h : i.val < 144720
              case pos =>
                have hir : i = (144719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144719
              case neg =>
                have hir : i = (144720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144720
        case neg =>
          by_cases h : i.val < 144724
          case pos =>
            by_cases h : i.val < 144722
            case pos =>
              have hir : i = (144721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144721
            case neg =>
              by_cases h : i.val < 144723
              case pos =>
                have hir : i = (144722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144722
              case neg =>
                have hir : i = (144723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144723
          case neg =>
            by_cases h : i.val < 144725
            case pos =>
              have hir : i = (144724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144724
            case neg =>
              by_cases h : i.val < 144726
              case pos =>
                have hir : i = (144725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144725
              case neg =>
                have hir : i = (144726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144726
      case neg =>
        by_cases h : i.val < 144733
        case pos =>
          by_cases h : i.val < 144730
          case pos =>
            by_cases h : i.val < 144728
            case pos =>
              have hir : i = (144727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144727
            case neg =>
              by_cases h : i.val < 144729
              case pos =>
                have hir : i = (144728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144728
              case neg =>
                have hir : i = (144729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144729
          case neg =>
            by_cases h : i.val < 144731
            case pos =>
              have hir : i = (144730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144730
            case neg =>
              by_cases h : i.val < 144732
              case pos =>
                have hir : i = (144731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144731
              case neg =>
                have hir : i = (144732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144732
        case neg =>
          by_cases h : i.val < 144736
          case pos =>
            by_cases h : i.val < 144734
            case pos =>
              have hir : i = (144733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144733
            case neg =>
              by_cases h : i.val < 144735
              case pos =>
                have hir : i = (144734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144734
              case neg =>
                have hir : i = (144735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144735
          case neg =>
            by_cases h : i.val < 144738
            case pos =>
              by_cases h : i.val < 144737
              case pos =>
                have hir : i = (144736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144736
              case neg =>
                have hir : i = (144737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144737
            case neg =>
              by_cases h : i.val < 144739
              case pos =>
                have hir : i = (144738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144738
              case neg =>
                have hir : i = (144739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I110

/-- The complete scalar relation interval [144740,144840). -/
theorem I111 (i : Fin 149155) (hlo : 144740 ≤ i.val) (hhi : i.val < 144840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 144790
  case pos =>
    by_cases h : i.val < 144765
    case pos =>
      by_cases h : i.val < 144752
      case pos =>
        by_cases h : i.val < 144746
        case pos =>
          by_cases h : i.val < 144743
          case pos =>
            by_cases h : i.val < 144741
            case pos =>
              have hir : i = (144740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144740
            case neg =>
              by_cases h : i.val < 144742
              case pos =>
                have hir : i = (144741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144741
              case neg =>
                have hir : i = (144742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144742
          case neg =>
            by_cases h : i.val < 144744
            case pos =>
              have hir : i = (144743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144743
            case neg =>
              by_cases h : i.val < 144745
              case pos =>
                have hir : i = (144744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144744
              case neg =>
                have hir : i = (144745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144745
        case neg =>
          by_cases h : i.val < 144749
          case pos =>
            by_cases h : i.val < 144747
            case pos =>
              have hir : i = (144746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144746
            case neg =>
              by_cases h : i.val < 144748
              case pos =>
                have hir : i = (144747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144747
              case neg =>
                have hir : i = (144748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144748
          case neg =>
            by_cases h : i.val < 144750
            case pos =>
              have hir : i = (144749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144749
            case neg =>
              by_cases h : i.val < 144751
              case pos =>
                have hir : i = (144750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144750
              case neg =>
                have hir : i = (144751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144751
      case neg =>
        by_cases h : i.val < 144758
        case pos =>
          by_cases h : i.val < 144755
          case pos =>
            by_cases h : i.val < 144753
            case pos =>
              have hir : i = (144752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144752
            case neg =>
              by_cases h : i.val < 144754
              case pos =>
                have hir : i = (144753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144753
              case neg =>
                have hir : i = (144754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144754
          case neg =>
            by_cases h : i.val < 144756
            case pos =>
              have hir : i = (144755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144755
            case neg =>
              by_cases h : i.val < 144757
              case pos =>
                have hir : i = (144756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144756
              case neg =>
                have hir : i = (144757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144757
        case neg =>
          by_cases h : i.val < 144761
          case pos =>
            by_cases h : i.val < 144759
            case pos =>
              have hir : i = (144758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144758
            case neg =>
              by_cases h : i.val < 144760
              case pos =>
                have hir : i = (144759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144759
              case neg =>
                have hir : i = (144760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144760
          case neg =>
            by_cases h : i.val < 144763
            case pos =>
              by_cases h : i.val < 144762
              case pos =>
                have hir : i = (144761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144761
              case neg =>
                have hir : i = (144762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144762
            case neg =>
              by_cases h : i.val < 144764
              case pos =>
                have hir : i = (144763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144763
              case neg =>
                have hir : i = (144764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144764
    case neg =>
      by_cases h : i.val < 144777
      case pos =>
        by_cases h : i.val < 144771
        case pos =>
          by_cases h : i.val < 144768
          case pos =>
            by_cases h : i.val < 144766
            case pos =>
              have hir : i = (144765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144765
            case neg =>
              by_cases h : i.val < 144767
              case pos =>
                have hir : i = (144766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144766
              case neg =>
                have hir : i = (144767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144767
          case neg =>
            by_cases h : i.val < 144769
            case pos =>
              have hir : i = (144768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144768
            case neg =>
              by_cases h : i.val < 144770
              case pos =>
                have hir : i = (144769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144769
              case neg =>
                have hir : i = (144770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144770
        case neg =>
          by_cases h : i.val < 144774
          case pos =>
            by_cases h : i.val < 144772
            case pos =>
              have hir : i = (144771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144771
            case neg =>
              by_cases h : i.val < 144773
              case pos =>
                have hir : i = (144772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144772
              case neg =>
                have hir : i = (144773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144773
          case neg =>
            by_cases h : i.val < 144775
            case pos =>
              have hir : i = (144774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144774
            case neg =>
              by_cases h : i.val < 144776
              case pos =>
                have hir : i = (144775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144775
              case neg =>
                have hir : i = (144776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144776
      case neg =>
        by_cases h : i.val < 144783
        case pos =>
          by_cases h : i.val < 144780
          case pos =>
            by_cases h : i.val < 144778
            case pos =>
              have hir : i = (144777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144777
            case neg =>
              by_cases h : i.val < 144779
              case pos =>
                have hir : i = (144778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144778
              case neg =>
                have hir : i = (144779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144779
          case neg =>
            by_cases h : i.val < 144781
            case pos =>
              have hir : i = (144780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144780
            case neg =>
              by_cases h : i.val < 144782
              case pos =>
                have hir : i = (144781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144781
              case neg =>
                have hir : i = (144782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144782
        case neg =>
          by_cases h : i.val < 144786
          case pos =>
            by_cases h : i.val < 144784
            case pos =>
              have hir : i = (144783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144783
            case neg =>
              by_cases h : i.val < 144785
              case pos =>
                have hir : i = (144784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144784
              case neg =>
                have hir : i = (144785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144785
          case neg =>
            by_cases h : i.val < 144788
            case pos =>
              by_cases h : i.val < 144787
              case pos =>
                have hir : i = (144786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144786
              case neg =>
                have hir : i = (144787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144787
            case neg =>
              by_cases h : i.val < 144789
              case pos =>
                have hir : i = (144788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144788
              case neg =>
                have hir : i = (144789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144789
  case neg =>
    by_cases h : i.val < 144815
    case pos =>
      by_cases h : i.val < 144802
      case pos =>
        by_cases h : i.val < 144796
        case pos =>
          by_cases h : i.val < 144793
          case pos =>
            by_cases h : i.val < 144791
            case pos =>
              have hir : i = (144790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144790
            case neg =>
              by_cases h : i.val < 144792
              case pos =>
                have hir : i = (144791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144791
              case neg =>
                have hir : i = (144792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144792
          case neg =>
            by_cases h : i.val < 144794
            case pos =>
              have hir : i = (144793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144793
            case neg =>
              by_cases h : i.val < 144795
              case pos =>
                have hir : i = (144794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144794
              case neg =>
                have hir : i = (144795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144795
        case neg =>
          by_cases h : i.val < 144799
          case pos =>
            by_cases h : i.val < 144797
            case pos =>
              have hir : i = (144796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144796
            case neg =>
              by_cases h : i.val < 144798
              case pos =>
                have hir : i = (144797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144797
              case neg =>
                have hir : i = (144798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144798
          case neg =>
            by_cases h : i.val < 144800
            case pos =>
              have hir : i = (144799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144799
            case neg =>
              by_cases h : i.val < 144801
              case pos =>
                have hir : i = (144800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144800
              case neg =>
                have hir : i = (144801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144801
      case neg =>
        by_cases h : i.val < 144808
        case pos =>
          by_cases h : i.val < 144805
          case pos =>
            by_cases h : i.val < 144803
            case pos =>
              have hir : i = (144802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144802
            case neg =>
              by_cases h : i.val < 144804
              case pos =>
                have hir : i = (144803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144803
              case neg =>
                have hir : i = (144804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144804
          case neg =>
            by_cases h : i.val < 144806
            case pos =>
              have hir : i = (144805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144805
            case neg =>
              by_cases h : i.val < 144807
              case pos =>
                have hir : i = (144806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144806
              case neg =>
                have hir : i = (144807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144807
        case neg =>
          by_cases h : i.val < 144811
          case pos =>
            by_cases h : i.val < 144809
            case pos =>
              have hir : i = (144808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144808
            case neg =>
              by_cases h : i.val < 144810
              case pos =>
                have hir : i = (144809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144809
              case neg =>
                have hir : i = (144810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144810
          case neg =>
            by_cases h : i.val < 144813
            case pos =>
              by_cases h : i.val < 144812
              case pos =>
                have hir : i = (144811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144811
              case neg =>
                have hir : i = (144812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144812
            case neg =>
              by_cases h : i.val < 144814
              case pos =>
                have hir : i = (144813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144813
              case neg =>
                have hir : i = (144814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144814
    case neg =>
      by_cases h : i.val < 144827
      case pos =>
        by_cases h : i.val < 144821
        case pos =>
          by_cases h : i.val < 144818
          case pos =>
            by_cases h : i.val < 144816
            case pos =>
              have hir : i = (144815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144815
            case neg =>
              by_cases h : i.val < 144817
              case pos =>
                have hir : i = (144816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144816
              case neg =>
                have hir : i = (144817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144817
          case neg =>
            by_cases h : i.val < 144819
            case pos =>
              have hir : i = (144818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144818
            case neg =>
              by_cases h : i.val < 144820
              case pos =>
                have hir : i = (144819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144819
              case neg =>
                have hir : i = (144820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144820
        case neg =>
          by_cases h : i.val < 144824
          case pos =>
            by_cases h : i.val < 144822
            case pos =>
              have hir : i = (144821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144821
            case neg =>
              by_cases h : i.val < 144823
              case pos =>
                have hir : i = (144822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144822
              case neg =>
                have hir : i = (144823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144823
          case neg =>
            by_cases h : i.val < 144825
            case pos =>
              have hir : i = (144824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144824
            case neg =>
              by_cases h : i.val < 144826
              case pos =>
                have hir : i = (144825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144825
              case neg =>
                have hir : i = (144826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144826
      case neg =>
        by_cases h : i.val < 144833
        case pos =>
          by_cases h : i.val < 144830
          case pos =>
            by_cases h : i.val < 144828
            case pos =>
              have hir : i = (144827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144827
            case neg =>
              by_cases h : i.val < 144829
              case pos =>
                have hir : i = (144828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144828
              case neg =>
                have hir : i = (144829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144829
          case neg =>
            by_cases h : i.val < 144831
            case pos =>
              have hir : i = (144830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144830
            case neg =>
              by_cases h : i.val < 144832
              case pos =>
                have hir : i = (144831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144831
              case neg =>
                have hir : i = (144832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144832
        case neg =>
          by_cases h : i.val < 144836
          case pos =>
            by_cases h : i.val < 144834
            case pos =>
              have hir : i = (144833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144833
            case neg =>
              by_cases h : i.val < 144835
              case pos =>
                have hir : i = (144834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144834
              case neg =>
                have hir : i = (144835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144835
          case neg =>
            by_cases h : i.val < 144838
            case pos =>
              by_cases h : i.val < 144837
              case pos =>
                have hir : i = (144836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144836
              case neg =>
                have hir : i = (144837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144837
            case neg =>
              by_cases h : i.val < 144839
              case pos =>
                have hir : i = (144838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144838
              case neg =>
                have hir : i = (144839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I111

/-- The complete scalar relation interval [144840,144940). -/
theorem I112 (i : Fin 149155) (hlo : 144840 ≤ i.val) (hhi : i.val < 144940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 144890
  case pos =>
    by_cases h : i.val < 144865
    case pos =>
      by_cases h : i.val < 144852
      case pos =>
        by_cases h : i.val < 144846
        case pos =>
          by_cases h : i.val < 144843
          case pos =>
            by_cases h : i.val < 144841
            case pos =>
              have hir : i = (144840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144840
            case neg =>
              by_cases h : i.val < 144842
              case pos =>
                have hir : i = (144841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144841
              case neg =>
                have hir : i = (144842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144842
          case neg =>
            by_cases h : i.val < 144844
            case pos =>
              have hir : i = (144843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144843
            case neg =>
              by_cases h : i.val < 144845
              case pos =>
                have hir : i = (144844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144844
              case neg =>
                have hir : i = (144845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144845
        case neg =>
          by_cases h : i.val < 144849
          case pos =>
            by_cases h : i.val < 144847
            case pos =>
              have hir : i = (144846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144846
            case neg =>
              by_cases h : i.val < 144848
              case pos =>
                have hir : i = (144847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144847
              case neg =>
                have hir : i = (144848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144848
          case neg =>
            by_cases h : i.val < 144850
            case pos =>
              have hir : i = (144849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144849
            case neg =>
              by_cases h : i.val < 144851
              case pos =>
                have hir : i = (144850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144850
              case neg =>
                have hir : i = (144851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144851
      case neg =>
        by_cases h : i.val < 144858
        case pos =>
          by_cases h : i.val < 144855
          case pos =>
            by_cases h : i.val < 144853
            case pos =>
              have hir : i = (144852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144852
            case neg =>
              by_cases h : i.val < 144854
              case pos =>
                have hir : i = (144853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144853
              case neg =>
                have hir : i = (144854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144854
          case neg =>
            by_cases h : i.val < 144856
            case pos =>
              have hir : i = (144855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144855
            case neg =>
              by_cases h : i.val < 144857
              case pos =>
                have hir : i = (144856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144856
              case neg =>
                have hir : i = (144857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144857
        case neg =>
          by_cases h : i.val < 144861
          case pos =>
            by_cases h : i.val < 144859
            case pos =>
              have hir : i = (144858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144858
            case neg =>
              by_cases h : i.val < 144860
              case pos =>
                have hir : i = (144859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144859
              case neg =>
                have hir : i = (144860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144860
          case neg =>
            by_cases h : i.val < 144863
            case pos =>
              by_cases h : i.val < 144862
              case pos =>
                have hir : i = (144861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144861
              case neg =>
                have hir : i = (144862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144862
            case neg =>
              by_cases h : i.val < 144864
              case pos =>
                have hir : i = (144863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144863
              case neg =>
                have hir : i = (144864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144864
    case neg =>
      by_cases h : i.val < 144877
      case pos =>
        by_cases h : i.val < 144871
        case pos =>
          by_cases h : i.val < 144868
          case pos =>
            by_cases h : i.val < 144866
            case pos =>
              have hir : i = (144865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144865
            case neg =>
              by_cases h : i.val < 144867
              case pos =>
                have hir : i = (144866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144866
              case neg =>
                have hir : i = (144867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144867
          case neg =>
            by_cases h : i.val < 144869
            case pos =>
              have hir : i = (144868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144868
            case neg =>
              by_cases h : i.val < 144870
              case pos =>
                have hir : i = (144869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144869
              case neg =>
                have hir : i = (144870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144870
        case neg =>
          by_cases h : i.val < 144874
          case pos =>
            by_cases h : i.val < 144872
            case pos =>
              have hir : i = (144871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144871
            case neg =>
              by_cases h : i.val < 144873
              case pos =>
                have hir : i = (144872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144872
              case neg =>
                have hir : i = (144873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144873
          case neg =>
            by_cases h : i.val < 144875
            case pos =>
              have hir : i = (144874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144874
            case neg =>
              by_cases h : i.val < 144876
              case pos =>
                have hir : i = (144875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144875
              case neg =>
                have hir : i = (144876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144876
      case neg =>
        by_cases h : i.val < 144883
        case pos =>
          by_cases h : i.val < 144880
          case pos =>
            by_cases h : i.val < 144878
            case pos =>
              have hir : i = (144877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144877
            case neg =>
              by_cases h : i.val < 144879
              case pos =>
                have hir : i = (144878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144878
              case neg =>
                have hir : i = (144879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144879
          case neg =>
            by_cases h : i.val < 144881
            case pos =>
              have hir : i = (144880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144880
            case neg =>
              by_cases h : i.val < 144882
              case pos =>
                have hir : i = (144881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144881
              case neg =>
                have hir : i = (144882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144882
        case neg =>
          by_cases h : i.val < 144886
          case pos =>
            by_cases h : i.val < 144884
            case pos =>
              have hir : i = (144883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144883
            case neg =>
              by_cases h : i.val < 144885
              case pos =>
                have hir : i = (144884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144884
              case neg =>
                have hir : i = (144885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144885
          case neg =>
            by_cases h : i.val < 144888
            case pos =>
              by_cases h : i.val < 144887
              case pos =>
                have hir : i = (144886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144886
              case neg =>
                have hir : i = (144887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144887
            case neg =>
              by_cases h : i.val < 144889
              case pos =>
                have hir : i = (144888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144888
              case neg =>
                have hir : i = (144889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144889
  case neg =>
    by_cases h : i.val < 144915
    case pos =>
      by_cases h : i.val < 144902
      case pos =>
        by_cases h : i.val < 144896
        case pos =>
          by_cases h : i.val < 144893
          case pos =>
            by_cases h : i.val < 144891
            case pos =>
              have hir : i = (144890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144890
            case neg =>
              by_cases h : i.val < 144892
              case pos =>
                have hir : i = (144891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144891
              case neg =>
                have hir : i = (144892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144892
          case neg =>
            by_cases h : i.val < 144894
            case pos =>
              have hir : i = (144893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144893
            case neg =>
              by_cases h : i.val < 144895
              case pos =>
                have hir : i = (144894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144894
              case neg =>
                have hir : i = (144895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144895
        case neg =>
          by_cases h : i.val < 144899
          case pos =>
            by_cases h : i.val < 144897
            case pos =>
              have hir : i = (144896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144896
            case neg =>
              by_cases h : i.val < 144898
              case pos =>
                have hir : i = (144897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144897
              case neg =>
                have hir : i = (144898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144898
          case neg =>
            by_cases h : i.val < 144900
            case pos =>
              have hir : i = (144899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144899
            case neg =>
              by_cases h : i.val < 144901
              case pos =>
                have hir : i = (144900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144900
              case neg =>
                have hir : i = (144901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144901
      case neg =>
        by_cases h : i.val < 144908
        case pos =>
          by_cases h : i.val < 144905
          case pos =>
            by_cases h : i.val < 144903
            case pos =>
              have hir : i = (144902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144902
            case neg =>
              by_cases h : i.val < 144904
              case pos =>
                have hir : i = (144903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144903
              case neg =>
                have hir : i = (144904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144904
          case neg =>
            by_cases h : i.val < 144906
            case pos =>
              have hir : i = (144905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144905
            case neg =>
              by_cases h : i.val < 144907
              case pos =>
                have hir : i = (144906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144906
              case neg =>
                have hir : i = (144907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144907
        case neg =>
          by_cases h : i.val < 144911
          case pos =>
            by_cases h : i.val < 144909
            case pos =>
              have hir : i = (144908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144908
            case neg =>
              by_cases h : i.val < 144910
              case pos =>
                have hir : i = (144909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144909
              case neg =>
                have hir : i = (144910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144910
          case neg =>
            by_cases h : i.val < 144913
            case pos =>
              by_cases h : i.val < 144912
              case pos =>
                have hir : i = (144911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144911
              case neg =>
                have hir : i = (144912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144912
            case neg =>
              by_cases h : i.val < 144914
              case pos =>
                have hir : i = (144913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144913
              case neg =>
                have hir : i = (144914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144914
    case neg =>
      by_cases h : i.val < 144927
      case pos =>
        by_cases h : i.val < 144921
        case pos =>
          by_cases h : i.val < 144918
          case pos =>
            by_cases h : i.val < 144916
            case pos =>
              have hir : i = (144915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144915
            case neg =>
              by_cases h : i.val < 144917
              case pos =>
                have hir : i = (144916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144916
              case neg =>
                have hir : i = (144917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144917
          case neg =>
            by_cases h : i.val < 144919
            case pos =>
              have hir : i = (144918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144918
            case neg =>
              by_cases h : i.val < 144920
              case pos =>
                have hir : i = (144919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144919
              case neg =>
                have hir : i = (144920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144920
        case neg =>
          by_cases h : i.val < 144924
          case pos =>
            by_cases h : i.val < 144922
            case pos =>
              have hir : i = (144921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144921
            case neg =>
              by_cases h : i.val < 144923
              case pos =>
                have hir : i = (144922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144922
              case neg =>
                have hir : i = (144923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144923
          case neg =>
            by_cases h : i.val < 144925
            case pos =>
              have hir : i = (144924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144924
            case neg =>
              by_cases h : i.val < 144926
              case pos =>
                have hir : i = (144925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144925
              case neg =>
                have hir : i = (144926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144926
      case neg =>
        by_cases h : i.val < 144933
        case pos =>
          by_cases h : i.val < 144930
          case pos =>
            by_cases h : i.val < 144928
            case pos =>
              have hir : i = (144927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144927
            case neg =>
              by_cases h : i.val < 144929
              case pos =>
                have hir : i = (144928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144928
              case neg =>
                have hir : i = (144929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144929
          case neg =>
            by_cases h : i.val < 144931
            case pos =>
              have hir : i = (144930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144930
            case neg =>
              by_cases h : i.val < 144932
              case pos =>
                have hir : i = (144931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144931
              case neg =>
                have hir : i = (144932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144932
        case neg =>
          by_cases h : i.val < 144936
          case pos =>
            by_cases h : i.val < 144934
            case pos =>
              have hir : i = (144933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144933
            case neg =>
              by_cases h : i.val < 144935
              case pos =>
                have hir : i = (144934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144934
              case neg =>
                have hir : i = (144935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144935
          case neg =>
            by_cases h : i.val < 144938
            case pos =>
              by_cases h : i.val < 144937
              case pos =>
                have hir : i = (144936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144936
              case neg =>
                have hir : i = (144937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144937
            case neg =>
              by_cases h : i.val < 144939
              case pos =>
                have hir : i = (144938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144938
              case neg =>
                have hir : i = (144939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I112

/-- The complete scalar relation interval [144940,145040). -/
theorem I113 (i : Fin 149155) (hlo : 144940 ≤ i.val) (hhi : i.val < 145040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 144990
  case pos =>
    by_cases h : i.val < 144965
    case pos =>
      by_cases h : i.val < 144952
      case pos =>
        by_cases h : i.val < 144946
        case pos =>
          by_cases h : i.val < 144943
          case pos =>
            by_cases h : i.val < 144941
            case pos =>
              have hir : i = (144940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144940
            case neg =>
              by_cases h : i.val < 144942
              case pos =>
                have hir : i = (144941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144941
              case neg =>
                have hir : i = (144942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144942
          case neg =>
            by_cases h : i.val < 144944
            case pos =>
              have hir : i = (144943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144943
            case neg =>
              by_cases h : i.val < 144945
              case pos =>
                have hir : i = (144944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144944
              case neg =>
                have hir : i = (144945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144945
        case neg =>
          by_cases h : i.val < 144949
          case pos =>
            by_cases h : i.val < 144947
            case pos =>
              have hir : i = (144946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144946
            case neg =>
              by_cases h : i.val < 144948
              case pos =>
                have hir : i = (144947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144947
              case neg =>
                have hir : i = (144948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144948
          case neg =>
            by_cases h : i.val < 144950
            case pos =>
              have hir : i = (144949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144949
            case neg =>
              by_cases h : i.val < 144951
              case pos =>
                have hir : i = (144950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144950
              case neg =>
                have hir : i = (144951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144951
      case neg =>
        by_cases h : i.val < 144958
        case pos =>
          by_cases h : i.val < 144955
          case pos =>
            by_cases h : i.val < 144953
            case pos =>
              have hir : i = (144952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144952
            case neg =>
              by_cases h : i.val < 144954
              case pos =>
                have hir : i = (144953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144953
              case neg =>
                have hir : i = (144954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144954
          case neg =>
            by_cases h : i.val < 144956
            case pos =>
              have hir : i = (144955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144955
            case neg =>
              by_cases h : i.val < 144957
              case pos =>
                have hir : i = (144956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144956
              case neg =>
                have hir : i = (144957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144957
        case neg =>
          by_cases h : i.val < 144961
          case pos =>
            by_cases h : i.val < 144959
            case pos =>
              have hir : i = (144958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144958
            case neg =>
              by_cases h : i.val < 144960
              case pos =>
                have hir : i = (144959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144959
              case neg =>
                have hir : i = (144960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144960
          case neg =>
            by_cases h : i.val < 144963
            case pos =>
              by_cases h : i.val < 144962
              case pos =>
                have hir : i = (144961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144961
              case neg =>
                have hir : i = (144962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144962
            case neg =>
              by_cases h : i.val < 144964
              case pos =>
                have hir : i = (144963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144963
              case neg =>
                have hir : i = (144964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144964
    case neg =>
      by_cases h : i.val < 144977
      case pos =>
        by_cases h : i.val < 144971
        case pos =>
          by_cases h : i.val < 144968
          case pos =>
            by_cases h : i.val < 144966
            case pos =>
              have hir : i = (144965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144965
            case neg =>
              by_cases h : i.val < 144967
              case pos =>
                have hir : i = (144966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144966
              case neg =>
                have hir : i = (144967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144967
          case neg =>
            by_cases h : i.val < 144969
            case pos =>
              have hir : i = (144968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144968
            case neg =>
              by_cases h : i.val < 144970
              case pos =>
                have hir : i = (144969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144969
              case neg =>
                have hir : i = (144970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144970
        case neg =>
          by_cases h : i.val < 144974
          case pos =>
            by_cases h : i.val < 144972
            case pos =>
              have hir : i = (144971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144971
            case neg =>
              by_cases h : i.val < 144973
              case pos =>
                have hir : i = (144972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144972
              case neg =>
                have hir : i = (144973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144973
          case neg =>
            by_cases h : i.val < 144975
            case pos =>
              have hir : i = (144974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144974
            case neg =>
              by_cases h : i.val < 144976
              case pos =>
                have hir : i = (144975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144975
              case neg =>
                have hir : i = (144976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144976
      case neg =>
        by_cases h : i.val < 144983
        case pos =>
          by_cases h : i.val < 144980
          case pos =>
            by_cases h : i.val < 144978
            case pos =>
              have hir : i = (144977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144977
            case neg =>
              by_cases h : i.val < 144979
              case pos =>
                have hir : i = (144978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144978
              case neg =>
                have hir : i = (144979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144979
          case neg =>
            by_cases h : i.val < 144981
            case pos =>
              have hir : i = (144980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144980
            case neg =>
              by_cases h : i.val < 144982
              case pos =>
                have hir : i = (144981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144981
              case neg =>
                have hir : i = (144982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144982
        case neg =>
          by_cases h : i.val < 144986
          case pos =>
            by_cases h : i.val < 144984
            case pos =>
              have hir : i = (144983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144983
            case neg =>
              by_cases h : i.val < 144985
              case pos =>
                have hir : i = (144984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144984
              case neg =>
                have hir : i = (144985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144985
          case neg =>
            by_cases h : i.val < 144988
            case pos =>
              by_cases h : i.val < 144987
              case pos =>
                have hir : i = (144986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144986
              case neg =>
                have hir : i = (144987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144987
            case neg =>
              by_cases h : i.val < 144989
              case pos =>
                have hir : i = (144988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144988
              case neg =>
                have hir : i = (144989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144989
  case neg =>
    by_cases h : i.val < 145015
    case pos =>
      by_cases h : i.val < 145002
      case pos =>
        by_cases h : i.val < 144996
        case pos =>
          by_cases h : i.val < 144993
          case pos =>
            by_cases h : i.val < 144991
            case pos =>
              have hir : i = (144990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144990
            case neg =>
              by_cases h : i.val < 144992
              case pos =>
                have hir : i = (144991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144991
              case neg =>
                have hir : i = (144992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144992
          case neg =>
            by_cases h : i.val < 144994
            case pos =>
              have hir : i = (144993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144993
            case neg =>
              by_cases h : i.val < 144995
              case pos =>
                have hir : i = (144994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144994
              case neg =>
                have hir : i = (144995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144995
        case neg =>
          by_cases h : i.val < 144999
          case pos =>
            by_cases h : i.val < 144997
            case pos =>
              have hir : i = (144996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144996
            case neg =>
              by_cases h : i.val < 144998
              case pos =>
                have hir : i = (144997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144997
              case neg =>
                have hir : i = (144998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144998
          case neg =>
            by_cases h : i.val < 145000
            case pos =>
              have hir : i = (144999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144999
            case neg =>
              by_cases h : i.val < 145001
              case pos =>
                have hir : i = (145000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145000
              case neg =>
                have hir : i = (145001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145001
      case neg =>
        by_cases h : i.val < 145008
        case pos =>
          by_cases h : i.val < 145005
          case pos =>
            by_cases h : i.val < 145003
            case pos =>
              have hir : i = (145002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145002
            case neg =>
              by_cases h : i.val < 145004
              case pos =>
                have hir : i = (145003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145003
              case neg =>
                have hir : i = (145004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145004
          case neg =>
            by_cases h : i.val < 145006
            case pos =>
              have hir : i = (145005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145005
            case neg =>
              by_cases h : i.val < 145007
              case pos =>
                have hir : i = (145006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145006
              case neg =>
                have hir : i = (145007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145007
        case neg =>
          by_cases h : i.val < 145011
          case pos =>
            by_cases h : i.val < 145009
            case pos =>
              have hir : i = (145008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145008
            case neg =>
              by_cases h : i.val < 145010
              case pos =>
                have hir : i = (145009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145009
              case neg =>
                have hir : i = (145010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145010
          case neg =>
            by_cases h : i.val < 145013
            case pos =>
              by_cases h : i.val < 145012
              case pos =>
                have hir : i = (145011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145011
              case neg =>
                have hir : i = (145012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145012
            case neg =>
              by_cases h : i.val < 145014
              case pos =>
                have hir : i = (145013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145013
              case neg =>
                have hir : i = (145014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145014
    case neg =>
      by_cases h : i.val < 145027
      case pos =>
        by_cases h : i.val < 145021
        case pos =>
          by_cases h : i.val < 145018
          case pos =>
            by_cases h : i.val < 145016
            case pos =>
              have hir : i = (145015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145015
            case neg =>
              by_cases h : i.val < 145017
              case pos =>
                have hir : i = (145016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145016
              case neg =>
                have hir : i = (145017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145017
          case neg =>
            by_cases h : i.val < 145019
            case pos =>
              have hir : i = (145018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145018
            case neg =>
              by_cases h : i.val < 145020
              case pos =>
                have hir : i = (145019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145019
              case neg =>
                have hir : i = (145020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145020
        case neg =>
          by_cases h : i.val < 145024
          case pos =>
            by_cases h : i.val < 145022
            case pos =>
              have hir : i = (145021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145021
            case neg =>
              by_cases h : i.val < 145023
              case pos =>
                have hir : i = (145022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145022
              case neg =>
                have hir : i = (145023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145023
          case neg =>
            by_cases h : i.val < 145025
            case pos =>
              have hir : i = (145024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145024
            case neg =>
              by_cases h : i.val < 145026
              case pos =>
                have hir : i = (145025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145025
              case neg =>
                have hir : i = (145026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145026
      case neg =>
        by_cases h : i.val < 145033
        case pos =>
          by_cases h : i.val < 145030
          case pos =>
            by_cases h : i.val < 145028
            case pos =>
              have hir : i = (145027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145027
            case neg =>
              by_cases h : i.val < 145029
              case pos =>
                have hir : i = (145028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145028
              case neg =>
                have hir : i = (145029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145029
          case neg =>
            by_cases h : i.val < 145031
            case pos =>
              have hir : i = (145030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145030
            case neg =>
              by_cases h : i.val < 145032
              case pos =>
                have hir : i = (145031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145031
              case neg =>
                have hir : i = (145032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145032
        case neg =>
          by_cases h : i.val < 145036
          case pos =>
            by_cases h : i.val < 145034
            case pos =>
              have hir : i = (145033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145033
            case neg =>
              by_cases h : i.val < 145035
              case pos =>
                have hir : i = (145034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145034
              case neg =>
                have hir : i = (145035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145035
          case neg =>
            by_cases h : i.val < 145038
            case pos =>
              by_cases h : i.val < 145037
              case pos =>
                have hir : i = (145036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145036
              case neg =>
                have hir : i = (145037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145037
            case neg =>
              by_cases h : i.val < 145039
              case pos =>
                have hir : i = (145038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145038
              case neg =>
                have hir : i = (145039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I113

/-- The complete scalar relation interval [145040,145140). -/
theorem I114 (i : Fin 149155) (hlo : 145040 ≤ i.val) (hhi : i.val < 145140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 145090
  case pos =>
    by_cases h : i.val < 145065
    case pos =>
      by_cases h : i.val < 145052
      case pos =>
        by_cases h : i.val < 145046
        case pos =>
          by_cases h : i.val < 145043
          case pos =>
            by_cases h : i.val < 145041
            case pos =>
              have hir : i = (145040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145040
            case neg =>
              by_cases h : i.val < 145042
              case pos =>
                have hir : i = (145041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145041
              case neg =>
                have hir : i = (145042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145042
          case neg =>
            by_cases h : i.val < 145044
            case pos =>
              have hir : i = (145043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145043
            case neg =>
              by_cases h : i.val < 145045
              case pos =>
                have hir : i = (145044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145044
              case neg =>
                have hir : i = (145045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145045
        case neg =>
          by_cases h : i.val < 145049
          case pos =>
            by_cases h : i.val < 145047
            case pos =>
              have hir : i = (145046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145046
            case neg =>
              by_cases h : i.val < 145048
              case pos =>
                have hir : i = (145047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145047
              case neg =>
                have hir : i = (145048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145048
          case neg =>
            by_cases h : i.val < 145050
            case pos =>
              have hir : i = (145049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145049
            case neg =>
              by_cases h : i.val < 145051
              case pos =>
                have hir : i = (145050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145050
              case neg =>
                have hir : i = (145051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145051
      case neg =>
        by_cases h : i.val < 145058
        case pos =>
          by_cases h : i.val < 145055
          case pos =>
            by_cases h : i.val < 145053
            case pos =>
              have hir : i = (145052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145052
            case neg =>
              by_cases h : i.val < 145054
              case pos =>
                have hir : i = (145053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145053
              case neg =>
                have hir : i = (145054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145054
          case neg =>
            by_cases h : i.val < 145056
            case pos =>
              have hir : i = (145055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145055
            case neg =>
              by_cases h : i.val < 145057
              case pos =>
                have hir : i = (145056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145056
              case neg =>
                have hir : i = (145057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145057
        case neg =>
          by_cases h : i.val < 145061
          case pos =>
            by_cases h : i.val < 145059
            case pos =>
              have hir : i = (145058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145058
            case neg =>
              by_cases h : i.val < 145060
              case pos =>
                have hir : i = (145059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145059
              case neg =>
                have hir : i = (145060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145060
          case neg =>
            by_cases h : i.val < 145063
            case pos =>
              by_cases h : i.val < 145062
              case pos =>
                have hir : i = (145061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145061
              case neg =>
                have hir : i = (145062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145062
            case neg =>
              by_cases h : i.val < 145064
              case pos =>
                have hir : i = (145063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145063
              case neg =>
                have hir : i = (145064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145064
    case neg =>
      by_cases h : i.val < 145077
      case pos =>
        by_cases h : i.val < 145071
        case pos =>
          by_cases h : i.val < 145068
          case pos =>
            by_cases h : i.val < 145066
            case pos =>
              have hir : i = (145065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145065
            case neg =>
              by_cases h : i.val < 145067
              case pos =>
                have hir : i = (145066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145066
              case neg =>
                have hir : i = (145067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145067
          case neg =>
            by_cases h : i.val < 145069
            case pos =>
              have hir : i = (145068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145068
            case neg =>
              by_cases h : i.val < 145070
              case pos =>
                have hir : i = (145069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145069
              case neg =>
                have hir : i = (145070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145070
        case neg =>
          by_cases h : i.val < 145074
          case pos =>
            by_cases h : i.val < 145072
            case pos =>
              have hir : i = (145071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145071
            case neg =>
              by_cases h : i.val < 145073
              case pos =>
                have hir : i = (145072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145072
              case neg =>
                have hir : i = (145073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145073
          case neg =>
            by_cases h : i.val < 145075
            case pos =>
              have hir : i = (145074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145074
            case neg =>
              by_cases h : i.val < 145076
              case pos =>
                have hir : i = (145075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145075
              case neg =>
                have hir : i = (145076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145076
      case neg =>
        by_cases h : i.val < 145083
        case pos =>
          by_cases h : i.val < 145080
          case pos =>
            by_cases h : i.val < 145078
            case pos =>
              have hir : i = (145077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145077
            case neg =>
              by_cases h : i.val < 145079
              case pos =>
                have hir : i = (145078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145078
              case neg =>
                have hir : i = (145079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145079
          case neg =>
            by_cases h : i.val < 145081
            case pos =>
              have hir : i = (145080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145080
            case neg =>
              by_cases h : i.val < 145082
              case pos =>
                have hir : i = (145081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145081
              case neg =>
                have hir : i = (145082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145082
        case neg =>
          by_cases h : i.val < 145086
          case pos =>
            by_cases h : i.val < 145084
            case pos =>
              have hir : i = (145083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145083
            case neg =>
              by_cases h : i.val < 145085
              case pos =>
                have hir : i = (145084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145084
              case neg =>
                have hir : i = (145085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145085
          case neg =>
            by_cases h : i.val < 145088
            case pos =>
              by_cases h : i.val < 145087
              case pos =>
                have hir : i = (145086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145086
              case neg =>
                have hir : i = (145087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145087
            case neg =>
              by_cases h : i.val < 145089
              case pos =>
                have hir : i = (145088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145088
              case neg =>
                have hir : i = (145089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145089
  case neg =>
    by_cases h : i.val < 145115
    case pos =>
      by_cases h : i.val < 145102
      case pos =>
        by_cases h : i.val < 145096
        case pos =>
          by_cases h : i.val < 145093
          case pos =>
            by_cases h : i.val < 145091
            case pos =>
              have hir : i = (145090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145090
            case neg =>
              by_cases h : i.val < 145092
              case pos =>
                have hir : i = (145091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145091
              case neg =>
                have hir : i = (145092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145092
          case neg =>
            by_cases h : i.val < 145094
            case pos =>
              have hir : i = (145093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145093
            case neg =>
              by_cases h : i.val < 145095
              case pos =>
                have hir : i = (145094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145094
              case neg =>
                have hir : i = (145095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145095
        case neg =>
          by_cases h : i.val < 145099
          case pos =>
            by_cases h : i.val < 145097
            case pos =>
              have hir : i = (145096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145096
            case neg =>
              by_cases h : i.val < 145098
              case pos =>
                have hir : i = (145097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145097
              case neg =>
                have hir : i = (145098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145098
          case neg =>
            by_cases h : i.val < 145100
            case pos =>
              have hir : i = (145099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145099
            case neg =>
              by_cases h : i.val < 145101
              case pos =>
                have hir : i = (145100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145100
              case neg =>
                have hir : i = (145101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145101
      case neg =>
        by_cases h : i.val < 145108
        case pos =>
          by_cases h : i.val < 145105
          case pos =>
            by_cases h : i.val < 145103
            case pos =>
              have hir : i = (145102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145102
            case neg =>
              by_cases h : i.val < 145104
              case pos =>
                have hir : i = (145103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145103
              case neg =>
                have hir : i = (145104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145104
          case neg =>
            by_cases h : i.val < 145106
            case pos =>
              have hir : i = (145105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145105
            case neg =>
              by_cases h : i.val < 145107
              case pos =>
                have hir : i = (145106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145106
              case neg =>
                have hir : i = (145107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145107
        case neg =>
          by_cases h : i.val < 145111
          case pos =>
            by_cases h : i.val < 145109
            case pos =>
              have hir : i = (145108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145108
            case neg =>
              by_cases h : i.val < 145110
              case pos =>
                have hir : i = (145109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145109
              case neg =>
                have hir : i = (145110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145110
          case neg =>
            by_cases h : i.val < 145113
            case pos =>
              by_cases h : i.val < 145112
              case pos =>
                have hir : i = (145111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145111
              case neg =>
                have hir : i = (145112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145112
            case neg =>
              by_cases h : i.val < 145114
              case pos =>
                have hir : i = (145113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145113
              case neg =>
                have hir : i = (145114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145114
    case neg =>
      by_cases h : i.val < 145127
      case pos =>
        by_cases h : i.val < 145121
        case pos =>
          by_cases h : i.val < 145118
          case pos =>
            by_cases h : i.val < 145116
            case pos =>
              have hir : i = (145115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145115
            case neg =>
              by_cases h : i.val < 145117
              case pos =>
                have hir : i = (145116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145116
              case neg =>
                have hir : i = (145117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145117
          case neg =>
            by_cases h : i.val < 145119
            case pos =>
              have hir : i = (145118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145118
            case neg =>
              by_cases h : i.val < 145120
              case pos =>
                have hir : i = (145119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145119
              case neg =>
                have hir : i = (145120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145120
        case neg =>
          by_cases h : i.val < 145124
          case pos =>
            by_cases h : i.val < 145122
            case pos =>
              have hir : i = (145121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145121
            case neg =>
              by_cases h : i.val < 145123
              case pos =>
                have hir : i = (145122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145122
              case neg =>
                have hir : i = (145123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145123
          case neg =>
            by_cases h : i.val < 145125
            case pos =>
              have hir : i = (145124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145124
            case neg =>
              by_cases h : i.val < 145126
              case pos =>
                have hir : i = (145125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145125
              case neg =>
                have hir : i = (145126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145126
      case neg =>
        by_cases h : i.val < 145133
        case pos =>
          by_cases h : i.val < 145130
          case pos =>
            by_cases h : i.val < 145128
            case pos =>
              have hir : i = (145127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145127
            case neg =>
              by_cases h : i.val < 145129
              case pos =>
                have hir : i = (145128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145128
              case neg =>
                have hir : i = (145129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145129
          case neg =>
            by_cases h : i.val < 145131
            case pos =>
              have hir : i = (145130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145130
            case neg =>
              by_cases h : i.val < 145132
              case pos =>
                have hir : i = (145131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145131
              case neg =>
                have hir : i = (145132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145132
        case neg =>
          by_cases h : i.val < 145136
          case pos =>
            by_cases h : i.val < 145134
            case pos =>
              have hir : i = (145133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145133
            case neg =>
              by_cases h : i.val < 145135
              case pos =>
                have hir : i = (145134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145134
              case neg =>
                have hir : i = (145135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145135
          case neg =>
            by_cases h : i.val < 145138
            case pos =>
              by_cases h : i.val < 145137
              case pos =>
                have hir : i = (145136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145136
              case neg =>
                have hir : i = (145137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145137
            case neg =>
              by_cases h : i.val < 145139
              case pos =>
                have hir : i = (145138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145138
              case neg =>
                have hir : i = (145139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I114

/-- The complete scalar relation interval [145140,145240). -/
theorem I115 (i : Fin 149155) (hlo : 145140 ≤ i.val) (hhi : i.val < 145240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 145190
  case pos =>
    by_cases h : i.val < 145165
    case pos =>
      by_cases h : i.val < 145152
      case pos =>
        by_cases h : i.val < 145146
        case pos =>
          by_cases h : i.val < 145143
          case pos =>
            by_cases h : i.val < 145141
            case pos =>
              have hir : i = (145140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145140
            case neg =>
              by_cases h : i.val < 145142
              case pos =>
                have hir : i = (145141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145141
              case neg =>
                have hir : i = (145142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145142
          case neg =>
            by_cases h : i.val < 145144
            case pos =>
              have hir : i = (145143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145143
            case neg =>
              by_cases h : i.val < 145145
              case pos =>
                have hir : i = (145144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145144
              case neg =>
                have hir : i = (145145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145145
        case neg =>
          by_cases h : i.val < 145149
          case pos =>
            by_cases h : i.val < 145147
            case pos =>
              have hir : i = (145146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145146
            case neg =>
              by_cases h : i.val < 145148
              case pos =>
                have hir : i = (145147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145147
              case neg =>
                have hir : i = (145148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145148
          case neg =>
            by_cases h : i.val < 145150
            case pos =>
              have hir : i = (145149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145149
            case neg =>
              by_cases h : i.val < 145151
              case pos =>
                have hir : i = (145150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145150
              case neg =>
                have hir : i = (145151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145151
      case neg =>
        by_cases h : i.val < 145158
        case pos =>
          by_cases h : i.val < 145155
          case pos =>
            by_cases h : i.val < 145153
            case pos =>
              have hir : i = (145152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145152
            case neg =>
              by_cases h : i.val < 145154
              case pos =>
                have hir : i = (145153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145153
              case neg =>
                have hir : i = (145154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145154
          case neg =>
            by_cases h : i.val < 145156
            case pos =>
              have hir : i = (145155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145155
            case neg =>
              by_cases h : i.val < 145157
              case pos =>
                have hir : i = (145156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145156
              case neg =>
                have hir : i = (145157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145157
        case neg =>
          by_cases h : i.val < 145161
          case pos =>
            by_cases h : i.val < 145159
            case pos =>
              have hir : i = (145158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145158
            case neg =>
              by_cases h : i.val < 145160
              case pos =>
                have hir : i = (145159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145159
              case neg =>
                have hir : i = (145160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145160
          case neg =>
            by_cases h : i.val < 145163
            case pos =>
              by_cases h : i.val < 145162
              case pos =>
                have hir : i = (145161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145161
              case neg =>
                have hir : i = (145162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145162
            case neg =>
              by_cases h : i.val < 145164
              case pos =>
                have hir : i = (145163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145163
              case neg =>
                have hir : i = (145164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145164
    case neg =>
      by_cases h : i.val < 145177
      case pos =>
        by_cases h : i.val < 145171
        case pos =>
          by_cases h : i.val < 145168
          case pos =>
            by_cases h : i.val < 145166
            case pos =>
              have hir : i = (145165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145165
            case neg =>
              by_cases h : i.val < 145167
              case pos =>
                have hir : i = (145166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145166
              case neg =>
                have hir : i = (145167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145167
          case neg =>
            by_cases h : i.val < 145169
            case pos =>
              have hir : i = (145168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145168
            case neg =>
              by_cases h : i.val < 145170
              case pos =>
                have hir : i = (145169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145169
              case neg =>
                have hir : i = (145170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145170
        case neg =>
          by_cases h : i.val < 145174
          case pos =>
            by_cases h : i.val < 145172
            case pos =>
              have hir : i = (145171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145171
            case neg =>
              by_cases h : i.val < 145173
              case pos =>
                have hir : i = (145172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145172
              case neg =>
                have hir : i = (145173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145173
          case neg =>
            by_cases h : i.val < 145175
            case pos =>
              have hir : i = (145174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145174
            case neg =>
              by_cases h : i.val < 145176
              case pos =>
                have hir : i = (145175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145175
              case neg =>
                have hir : i = (145176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145176
      case neg =>
        by_cases h : i.val < 145183
        case pos =>
          by_cases h : i.val < 145180
          case pos =>
            by_cases h : i.val < 145178
            case pos =>
              have hir : i = (145177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145177
            case neg =>
              by_cases h : i.val < 145179
              case pos =>
                have hir : i = (145178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145178
              case neg =>
                have hir : i = (145179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145179
          case neg =>
            by_cases h : i.val < 145181
            case pos =>
              have hir : i = (145180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145180
            case neg =>
              by_cases h : i.val < 145182
              case pos =>
                have hir : i = (145181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145181
              case neg =>
                have hir : i = (145182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145182
        case neg =>
          by_cases h : i.val < 145186
          case pos =>
            by_cases h : i.val < 145184
            case pos =>
              have hir : i = (145183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145183
            case neg =>
              by_cases h : i.val < 145185
              case pos =>
                have hir : i = (145184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145184
              case neg =>
                have hir : i = (145185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145185
          case neg =>
            by_cases h : i.val < 145188
            case pos =>
              by_cases h : i.val < 145187
              case pos =>
                have hir : i = (145186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145186
              case neg =>
                have hir : i = (145187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145187
            case neg =>
              by_cases h : i.val < 145189
              case pos =>
                have hir : i = (145188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145188
              case neg =>
                have hir : i = (145189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145189
  case neg =>
    by_cases h : i.val < 145215
    case pos =>
      by_cases h : i.val < 145202
      case pos =>
        by_cases h : i.val < 145196
        case pos =>
          by_cases h : i.val < 145193
          case pos =>
            by_cases h : i.val < 145191
            case pos =>
              have hir : i = (145190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145190
            case neg =>
              by_cases h : i.val < 145192
              case pos =>
                have hir : i = (145191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145191
              case neg =>
                have hir : i = (145192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145192
          case neg =>
            by_cases h : i.val < 145194
            case pos =>
              have hir : i = (145193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145193
            case neg =>
              by_cases h : i.val < 145195
              case pos =>
                have hir : i = (145194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145194
              case neg =>
                have hir : i = (145195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145195
        case neg =>
          by_cases h : i.val < 145199
          case pos =>
            by_cases h : i.val < 145197
            case pos =>
              have hir : i = (145196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145196
            case neg =>
              by_cases h : i.val < 145198
              case pos =>
                have hir : i = (145197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145197
              case neg =>
                have hir : i = (145198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145198
          case neg =>
            by_cases h : i.val < 145200
            case pos =>
              have hir : i = (145199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145199
            case neg =>
              by_cases h : i.val < 145201
              case pos =>
                have hir : i = (145200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145200
              case neg =>
                have hir : i = (145201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145201
      case neg =>
        by_cases h : i.val < 145208
        case pos =>
          by_cases h : i.val < 145205
          case pos =>
            by_cases h : i.val < 145203
            case pos =>
              have hir : i = (145202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145202
            case neg =>
              by_cases h : i.val < 145204
              case pos =>
                have hir : i = (145203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145203
              case neg =>
                have hir : i = (145204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145204
          case neg =>
            by_cases h : i.val < 145206
            case pos =>
              have hir : i = (145205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145205
            case neg =>
              by_cases h : i.val < 145207
              case pos =>
                have hir : i = (145206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145206
              case neg =>
                have hir : i = (145207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145207
        case neg =>
          by_cases h : i.val < 145211
          case pos =>
            by_cases h : i.val < 145209
            case pos =>
              have hir : i = (145208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145208
            case neg =>
              by_cases h : i.val < 145210
              case pos =>
                have hir : i = (145209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145209
              case neg =>
                have hir : i = (145210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145210
          case neg =>
            by_cases h : i.val < 145213
            case pos =>
              by_cases h : i.val < 145212
              case pos =>
                have hir : i = (145211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145211
              case neg =>
                have hir : i = (145212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145212
            case neg =>
              by_cases h : i.val < 145214
              case pos =>
                have hir : i = (145213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145213
              case neg =>
                have hir : i = (145214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145214
    case neg =>
      by_cases h : i.val < 145227
      case pos =>
        by_cases h : i.val < 145221
        case pos =>
          by_cases h : i.val < 145218
          case pos =>
            by_cases h : i.val < 145216
            case pos =>
              have hir : i = (145215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145215
            case neg =>
              by_cases h : i.val < 145217
              case pos =>
                have hir : i = (145216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145216
              case neg =>
                have hir : i = (145217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145217
          case neg =>
            by_cases h : i.val < 145219
            case pos =>
              have hir : i = (145218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145218
            case neg =>
              by_cases h : i.val < 145220
              case pos =>
                have hir : i = (145219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145219
              case neg =>
                have hir : i = (145220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145220
        case neg =>
          by_cases h : i.val < 145224
          case pos =>
            by_cases h : i.val < 145222
            case pos =>
              have hir : i = (145221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145221
            case neg =>
              by_cases h : i.val < 145223
              case pos =>
                have hir : i = (145222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145222
              case neg =>
                have hir : i = (145223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145223
          case neg =>
            by_cases h : i.val < 145225
            case pos =>
              have hir : i = (145224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145224
            case neg =>
              by_cases h : i.val < 145226
              case pos =>
                have hir : i = (145225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145225
              case neg =>
                have hir : i = (145226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145226
      case neg =>
        by_cases h : i.val < 145233
        case pos =>
          by_cases h : i.val < 145230
          case pos =>
            by_cases h : i.val < 145228
            case pos =>
              have hir : i = (145227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145227
            case neg =>
              by_cases h : i.val < 145229
              case pos =>
                have hir : i = (145228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145228
              case neg =>
                have hir : i = (145229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145229
          case neg =>
            by_cases h : i.val < 145231
            case pos =>
              have hir : i = (145230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145230
            case neg =>
              by_cases h : i.val < 145232
              case pos =>
                have hir : i = (145231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145231
              case neg =>
                have hir : i = (145232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145232
        case neg =>
          by_cases h : i.val < 145236
          case pos =>
            by_cases h : i.val < 145234
            case pos =>
              have hir : i = (145233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145233
            case neg =>
              by_cases h : i.val < 145235
              case pos =>
                have hir : i = (145234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145234
              case neg =>
                have hir : i = (145235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145235
          case neg =>
            by_cases h : i.val < 145238
            case pos =>
              by_cases h : i.val < 145237
              case pos =>
                have hir : i = (145236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145236
              case neg =>
                have hir : i = (145237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145237
            case neg =>
              by_cases h : i.val < 145239
              case pos =>
                have hir : i = (145238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145238
              case neg =>
                have hir : i = (145239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I115

/-- The complete scalar relation interval [145240,145340). -/
theorem I116 (i : Fin 149155) (hlo : 145240 ≤ i.val) (hhi : i.val < 145340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 145290
  case pos =>
    by_cases h : i.val < 145265
    case pos =>
      by_cases h : i.val < 145252
      case pos =>
        by_cases h : i.val < 145246
        case pos =>
          by_cases h : i.val < 145243
          case pos =>
            by_cases h : i.val < 145241
            case pos =>
              have hir : i = (145240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145240
            case neg =>
              by_cases h : i.val < 145242
              case pos =>
                have hir : i = (145241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145241
              case neg =>
                have hir : i = (145242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145242
          case neg =>
            by_cases h : i.val < 145244
            case pos =>
              have hir : i = (145243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145243
            case neg =>
              by_cases h : i.val < 145245
              case pos =>
                have hir : i = (145244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145244
              case neg =>
                have hir : i = (145245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145245
        case neg =>
          by_cases h : i.val < 145249
          case pos =>
            by_cases h : i.val < 145247
            case pos =>
              have hir : i = (145246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145246
            case neg =>
              by_cases h : i.val < 145248
              case pos =>
                have hir : i = (145247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145247
              case neg =>
                have hir : i = (145248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145248
          case neg =>
            by_cases h : i.val < 145250
            case pos =>
              have hir : i = (145249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145249
            case neg =>
              by_cases h : i.val < 145251
              case pos =>
                have hir : i = (145250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145250
              case neg =>
                have hir : i = (145251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145251
      case neg =>
        by_cases h : i.val < 145258
        case pos =>
          by_cases h : i.val < 145255
          case pos =>
            by_cases h : i.val < 145253
            case pos =>
              have hir : i = (145252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145252
            case neg =>
              by_cases h : i.val < 145254
              case pos =>
                have hir : i = (145253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145253
              case neg =>
                have hir : i = (145254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145254
          case neg =>
            by_cases h : i.val < 145256
            case pos =>
              have hir : i = (145255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145255
            case neg =>
              by_cases h : i.val < 145257
              case pos =>
                have hir : i = (145256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145256
              case neg =>
                have hir : i = (145257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145257
        case neg =>
          by_cases h : i.val < 145261
          case pos =>
            by_cases h : i.val < 145259
            case pos =>
              have hir : i = (145258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145258
            case neg =>
              by_cases h : i.val < 145260
              case pos =>
                have hir : i = (145259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145259
              case neg =>
                have hir : i = (145260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145260
          case neg =>
            by_cases h : i.val < 145263
            case pos =>
              by_cases h : i.val < 145262
              case pos =>
                have hir : i = (145261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145261
              case neg =>
                have hir : i = (145262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145262
            case neg =>
              by_cases h : i.val < 145264
              case pos =>
                have hir : i = (145263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145263
              case neg =>
                have hir : i = (145264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145264
    case neg =>
      by_cases h : i.val < 145277
      case pos =>
        by_cases h : i.val < 145271
        case pos =>
          by_cases h : i.val < 145268
          case pos =>
            by_cases h : i.val < 145266
            case pos =>
              have hir : i = (145265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145265
            case neg =>
              by_cases h : i.val < 145267
              case pos =>
                have hir : i = (145266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145266
              case neg =>
                have hir : i = (145267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145267
          case neg =>
            by_cases h : i.val < 145269
            case pos =>
              have hir : i = (145268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145268
            case neg =>
              by_cases h : i.val < 145270
              case pos =>
                have hir : i = (145269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145269
              case neg =>
                have hir : i = (145270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145270
        case neg =>
          by_cases h : i.val < 145274
          case pos =>
            by_cases h : i.val < 145272
            case pos =>
              have hir : i = (145271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145271
            case neg =>
              by_cases h : i.val < 145273
              case pos =>
                have hir : i = (145272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145272
              case neg =>
                have hir : i = (145273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145273
          case neg =>
            by_cases h : i.val < 145275
            case pos =>
              have hir : i = (145274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145274
            case neg =>
              by_cases h : i.val < 145276
              case pos =>
                have hir : i = (145275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145275
              case neg =>
                have hir : i = (145276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145276
      case neg =>
        by_cases h : i.val < 145283
        case pos =>
          by_cases h : i.val < 145280
          case pos =>
            by_cases h : i.val < 145278
            case pos =>
              have hir : i = (145277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145277
            case neg =>
              by_cases h : i.val < 145279
              case pos =>
                have hir : i = (145278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145278
              case neg =>
                have hir : i = (145279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145279
          case neg =>
            by_cases h : i.val < 145281
            case pos =>
              have hir : i = (145280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145280
            case neg =>
              by_cases h : i.val < 145282
              case pos =>
                have hir : i = (145281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145281
              case neg =>
                have hir : i = (145282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145282
        case neg =>
          by_cases h : i.val < 145286
          case pos =>
            by_cases h : i.val < 145284
            case pos =>
              have hir : i = (145283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145283
            case neg =>
              by_cases h : i.val < 145285
              case pos =>
                have hir : i = (145284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145284
              case neg =>
                have hir : i = (145285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145285
          case neg =>
            by_cases h : i.val < 145288
            case pos =>
              by_cases h : i.val < 145287
              case pos =>
                have hir : i = (145286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145286
              case neg =>
                have hir : i = (145287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145287
            case neg =>
              by_cases h : i.val < 145289
              case pos =>
                have hir : i = (145288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145288
              case neg =>
                have hir : i = (145289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145289
  case neg =>
    by_cases h : i.val < 145315
    case pos =>
      by_cases h : i.val < 145302
      case pos =>
        by_cases h : i.val < 145296
        case pos =>
          by_cases h : i.val < 145293
          case pos =>
            by_cases h : i.val < 145291
            case pos =>
              have hir : i = (145290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145290
            case neg =>
              by_cases h : i.val < 145292
              case pos =>
                have hir : i = (145291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145291
              case neg =>
                have hir : i = (145292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145292
          case neg =>
            by_cases h : i.val < 145294
            case pos =>
              have hir : i = (145293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145293
            case neg =>
              by_cases h : i.val < 145295
              case pos =>
                have hir : i = (145294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145294
              case neg =>
                have hir : i = (145295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145295
        case neg =>
          by_cases h : i.val < 145299
          case pos =>
            by_cases h : i.val < 145297
            case pos =>
              have hir : i = (145296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145296
            case neg =>
              by_cases h : i.val < 145298
              case pos =>
                have hir : i = (145297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145297
              case neg =>
                have hir : i = (145298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145298
          case neg =>
            by_cases h : i.val < 145300
            case pos =>
              have hir : i = (145299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145299
            case neg =>
              by_cases h : i.val < 145301
              case pos =>
                have hir : i = (145300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145300
              case neg =>
                have hir : i = (145301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145301
      case neg =>
        by_cases h : i.val < 145308
        case pos =>
          by_cases h : i.val < 145305
          case pos =>
            by_cases h : i.val < 145303
            case pos =>
              have hir : i = (145302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145302
            case neg =>
              by_cases h : i.val < 145304
              case pos =>
                have hir : i = (145303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145303
              case neg =>
                have hir : i = (145304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145304
          case neg =>
            by_cases h : i.val < 145306
            case pos =>
              have hir : i = (145305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145305
            case neg =>
              by_cases h : i.val < 145307
              case pos =>
                have hir : i = (145306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145306
              case neg =>
                have hir : i = (145307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145307
        case neg =>
          by_cases h : i.val < 145311
          case pos =>
            by_cases h : i.val < 145309
            case pos =>
              have hir : i = (145308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145308
            case neg =>
              by_cases h : i.val < 145310
              case pos =>
                have hir : i = (145309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145309
              case neg =>
                have hir : i = (145310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145310
          case neg =>
            by_cases h : i.val < 145313
            case pos =>
              by_cases h : i.val < 145312
              case pos =>
                have hir : i = (145311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145311
              case neg =>
                have hir : i = (145312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145312
            case neg =>
              by_cases h : i.val < 145314
              case pos =>
                have hir : i = (145313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145313
              case neg =>
                have hir : i = (145314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145314
    case neg =>
      by_cases h : i.val < 145327
      case pos =>
        by_cases h : i.val < 145321
        case pos =>
          by_cases h : i.val < 145318
          case pos =>
            by_cases h : i.val < 145316
            case pos =>
              have hir : i = (145315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145315
            case neg =>
              by_cases h : i.val < 145317
              case pos =>
                have hir : i = (145316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145316
              case neg =>
                have hir : i = (145317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145317
          case neg =>
            by_cases h : i.val < 145319
            case pos =>
              have hir : i = (145318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145318
            case neg =>
              by_cases h : i.val < 145320
              case pos =>
                have hir : i = (145319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145319
              case neg =>
                have hir : i = (145320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145320
        case neg =>
          by_cases h : i.val < 145324
          case pos =>
            by_cases h : i.val < 145322
            case pos =>
              have hir : i = (145321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145321
            case neg =>
              by_cases h : i.val < 145323
              case pos =>
                have hir : i = (145322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145322
              case neg =>
                have hir : i = (145323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145323
          case neg =>
            by_cases h : i.val < 145325
            case pos =>
              have hir : i = (145324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145324
            case neg =>
              by_cases h : i.val < 145326
              case pos =>
                have hir : i = (145325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145325
              case neg =>
                have hir : i = (145326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145326
      case neg =>
        by_cases h : i.val < 145333
        case pos =>
          by_cases h : i.val < 145330
          case pos =>
            by_cases h : i.val < 145328
            case pos =>
              have hir : i = (145327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145327
            case neg =>
              by_cases h : i.val < 145329
              case pos =>
                have hir : i = (145328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145328
              case neg =>
                have hir : i = (145329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145329
          case neg =>
            by_cases h : i.val < 145331
            case pos =>
              have hir : i = (145330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145330
            case neg =>
              by_cases h : i.val < 145332
              case pos =>
                have hir : i = (145331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145331
              case neg =>
                have hir : i = (145332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145332
        case neg =>
          by_cases h : i.val < 145336
          case pos =>
            by_cases h : i.val < 145334
            case pos =>
              have hir : i = (145333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145333
            case neg =>
              by_cases h : i.val < 145335
              case pos =>
                have hir : i = (145334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145334
              case neg =>
                have hir : i = (145335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145335
          case neg =>
            by_cases h : i.val < 145338
            case pos =>
              by_cases h : i.val < 145337
              case pos =>
                have hir : i = (145336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145336
              case neg =>
                have hir : i = (145337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145337
            case neg =>
              by_cases h : i.val < 145339
              case pos =>
                have hir : i = (145338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145338
              case neg =>
                have hir : i = (145339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I116

/-- The complete scalar relation interval [145340,145440). -/
theorem I117 (i : Fin 149155) (hlo : 145340 ≤ i.val) (hhi : i.val < 145440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 145390
  case pos =>
    by_cases h : i.val < 145365
    case pos =>
      by_cases h : i.val < 145352
      case pos =>
        by_cases h : i.val < 145346
        case pos =>
          by_cases h : i.val < 145343
          case pos =>
            by_cases h : i.val < 145341
            case pos =>
              have hir : i = (145340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145340
            case neg =>
              by_cases h : i.val < 145342
              case pos =>
                have hir : i = (145341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145341
              case neg =>
                have hir : i = (145342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145342
          case neg =>
            by_cases h : i.val < 145344
            case pos =>
              have hir : i = (145343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145343
            case neg =>
              by_cases h : i.val < 145345
              case pos =>
                have hir : i = (145344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145344
              case neg =>
                have hir : i = (145345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145345
        case neg =>
          by_cases h : i.val < 145349
          case pos =>
            by_cases h : i.val < 145347
            case pos =>
              have hir : i = (145346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145346
            case neg =>
              by_cases h : i.val < 145348
              case pos =>
                have hir : i = (145347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145347
              case neg =>
                have hir : i = (145348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145348
          case neg =>
            by_cases h : i.val < 145350
            case pos =>
              have hir : i = (145349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145349
            case neg =>
              by_cases h : i.val < 145351
              case pos =>
                have hir : i = (145350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145350
              case neg =>
                have hir : i = (145351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145351
      case neg =>
        by_cases h : i.val < 145358
        case pos =>
          by_cases h : i.val < 145355
          case pos =>
            by_cases h : i.val < 145353
            case pos =>
              have hir : i = (145352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145352
            case neg =>
              by_cases h : i.val < 145354
              case pos =>
                have hir : i = (145353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145353
              case neg =>
                have hir : i = (145354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145354
          case neg =>
            by_cases h : i.val < 145356
            case pos =>
              have hir : i = (145355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145355
            case neg =>
              by_cases h : i.val < 145357
              case pos =>
                have hir : i = (145356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145356
              case neg =>
                have hir : i = (145357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145357
        case neg =>
          by_cases h : i.val < 145361
          case pos =>
            by_cases h : i.val < 145359
            case pos =>
              have hir : i = (145358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145358
            case neg =>
              by_cases h : i.val < 145360
              case pos =>
                have hir : i = (145359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145359
              case neg =>
                have hir : i = (145360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145360
          case neg =>
            by_cases h : i.val < 145363
            case pos =>
              by_cases h : i.val < 145362
              case pos =>
                have hir : i = (145361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145361
              case neg =>
                have hir : i = (145362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145362
            case neg =>
              by_cases h : i.val < 145364
              case pos =>
                have hir : i = (145363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145363
              case neg =>
                have hir : i = (145364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145364
    case neg =>
      by_cases h : i.val < 145377
      case pos =>
        by_cases h : i.val < 145371
        case pos =>
          by_cases h : i.val < 145368
          case pos =>
            by_cases h : i.val < 145366
            case pos =>
              have hir : i = (145365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145365
            case neg =>
              by_cases h : i.val < 145367
              case pos =>
                have hir : i = (145366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145366
              case neg =>
                have hir : i = (145367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145367
          case neg =>
            by_cases h : i.val < 145369
            case pos =>
              have hir : i = (145368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145368
            case neg =>
              by_cases h : i.val < 145370
              case pos =>
                have hir : i = (145369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145369
              case neg =>
                have hir : i = (145370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145370
        case neg =>
          by_cases h : i.val < 145374
          case pos =>
            by_cases h : i.val < 145372
            case pos =>
              have hir : i = (145371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145371
            case neg =>
              by_cases h : i.val < 145373
              case pos =>
                have hir : i = (145372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145372
              case neg =>
                have hir : i = (145373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145373
          case neg =>
            by_cases h : i.val < 145375
            case pos =>
              have hir : i = (145374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145374
            case neg =>
              by_cases h : i.val < 145376
              case pos =>
                have hir : i = (145375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145375
              case neg =>
                have hir : i = (145376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145376
      case neg =>
        by_cases h : i.val < 145383
        case pos =>
          by_cases h : i.val < 145380
          case pos =>
            by_cases h : i.val < 145378
            case pos =>
              have hir : i = (145377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145377
            case neg =>
              by_cases h : i.val < 145379
              case pos =>
                have hir : i = (145378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145378
              case neg =>
                have hir : i = (145379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145379
          case neg =>
            by_cases h : i.val < 145381
            case pos =>
              have hir : i = (145380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145380
            case neg =>
              by_cases h : i.val < 145382
              case pos =>
                have hir : i = (145381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145381
              case neg =>
                have hir : i = (145382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145382
        case neg =>
          by_cases h : i.val < 145386
          case pos =>
            by_cases h : i.val < 145384
            case pos =>
              have hir : i = (145383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145383
            case neg =>
              by_cases h : i.val < 145385
              case pos =>
                have hir : i = (145384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145384
              case neg =>
                have hir : i = (145385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145385
          case neg =>
            by_cases h : i.val < 145388
            case pos =>
              by_cases h : i.val < 145387
              case pos =>
                have hir : i = (145386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145386
              case neg =>
                have hir : i = (145387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145387
            case neg =>
              by_cases h : i.val < 145389
              case pos =>
                have hir : i = (145388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145388
              case neg =>
                have hir : i = (145389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145389
  case neg =>
    by_cases h : i.val < 145415
    case pos =>
      by_cases h : i.val < 145402
      case pos =>
        by_cases h : i.val < 145396
        case pos =>
          by_cases h : i.val < 145393
          case pos =>
            by_cases h : i.val < 145391
            case pos =>
              have hir : i = (145390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145390
            case neg =>
              by_cases h : i.val < 145392
              case pos =>
                have hir : i = (145391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145391
              case neg =>
                have hir : i = (145392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145392
          case neg =>
            by_cases h : i.val < 145394
            case pos =>
              have hir : i = (145393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145393
            case neg =>
              by_cases h : i.val < 145395
              case pos =>
                have hir : i = (145394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145394
              case neg =>
                have hir : i = (145395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145395
        case neg =>
          by_cases h : i.val < 145399
          case pos =>
            by_cases h : i.val < 145397
            case pos =>
              have hir : i = (145396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145396
            case neg =>
              by_cases h : i.val < 145398
              case pos =>
                have hir : i = (145397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145397
              case neg =>
                have hir : i = (145398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145398
          case neg =>
            by_cases h : i.val < 145400
            case pos =>
              have hir : i = (145399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145399
            case neg =>
              by_cases h : i.val < 145401
              case pos =>
                have hir : i = (145400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145400
              case neg =>
                have hir : i = (145401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145401
      case neg =>
        by_cases h : i.val < 145408
        case pos =>
          by_cases h : i.val < 145405
          case pos =>
            by_cases h : i.val < 145403
            case pos =>
              have hir : i = (145402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145402
            case neg =>
              by_cases h : i.val < 145404
              case pos =>
                have hir : i = (145403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145403
              case neg =>
                have hir : i = (145404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145404
          case neg =>
            by_cases h : i.val < 145406
            case pos =>
              have hir : i = (145405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145405
            case neg =>
              by_cases h : i.val < 145407
              case pos =>
                have hir : i = (145406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145406
              case neg =>
                have hir : i = (145407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145407
        case neg =>
          by_cases h : i.val < 145411
          case pos =>
            by_cases h : i.val < 145409
            case pos =>
              have hir : i = (145408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145408
            case neg =>
              by_cases h : i.val < 145410
              case pos =>
                have hir : i = (145409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145409
              case neg =>
                have hir : i = (145410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145410
          case neg =>
            by_cases h : i.val < 145413
            case pos =>
              by_cases h : i.val < 145412
              case pos =>
                have hir : i = (145411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145411
              case neg =>
                have hir : i = (145412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145412
            case neg =>
              by_cases h : i.val < 145414
              case pos =>
                have hir : i = (145413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145413
              case neg =>
                have hir : i = (145414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145414
    case neg =>
      by_cases h : i.val < 145427
      case pos =>
        by_cases h : i.val < 145421
        case pos =>
          by_cases h : i.val < 145418
          case pos =>
            by_cases h : i.val < 145416
            case pos =>
              have hir : i = (145415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145415
            case neg =>
              by_cases h : i.val < 145417
              case pos =>
                have hir : i = (145416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145416
              case neg =>
                have hir : i = (145417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145417
          case neg =>
            by_cases h : i.val < 145419
            case pos =>
              have hir : i = (145418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145418
            case neg =>
              by_cases h : i.val < 145420
              case pos =>
                have hir : i = (145419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145419
              case neg =>
                have hir : i = (145420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145420
        case neg =>
          by_cases h : i.val < 145424
          case pos =>
            by_cases h : i.val < 145422
            case pos =>
              have hir : i = (145421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145421
            case neg =>
              by_cases h : i.val < 145423
              case pos =>
                have hir : i = (145422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145422
              case neg =>
                have hir : i = (145423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145423
          case neg =>
            by_cases h : i.val < 145425
            case pos =>
              have hir : i = (145424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145424
            case neg =>
              by_cases h : i.val < 145426
              case pos =>
                have hir : i = (145425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145425
              case neg =>
                have hir : i = (145426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145426
      case neg =>
        by_cases h : i.val < 145433
        case pos =>
          by_cases h : i.val < 145430
          case pos =>
            by_cases h : i.val < 145428
            case pos =>
              have hir : i = (145427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145427
            case neg =>
              by_cases h : i.val < 145429
              case pos =>
                have hir : i = (145428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145428
              case neg =>
                have hir : i = (145429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145429
          case neg =>
            by_cases h : i.val < 145431
            case pos =>
              have hir : i = (145430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145430
            case neg =>
              by_cases h : i.val < 145432
              case pos =>
                have hir : i = (145431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145431
              case neg =>
                have hir : i = (145432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145432
        case neg =>
          by_cases h : i.val < 145436
          case pos =>
            by_cases h : i.val < 145434
            case pos =>
              have hir : i = (145433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145433
            case neg =>
              by_cases h : i.val < 145435
              case pos =>
                have hir : i = (145434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145434
              case neg =>
                have hir : i = (145435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145435
          case neg =>
            by_cases h : i.val < 145438
            case pos =>
              by_cases h : i.val < 145437
              case pos =>
                have hir : i = (145436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145436
              case neg =>
                have hir : i = (145437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145437
            case neg =>
              by_cases h : i.val < 145439
              case pos =>
                have hir : i = (145438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145438
              case neg =>
                have hir : i = (145439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I117

/-- The complete scalar relation interval [145440,145540). -/
theorem I118 (i : Fin 149155) (hlo : 145440 ≤ i.val) (hhi : i.val < 145540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 145490
  case pos =>
    by_cases h : i.val < 145465
    case pos =>
      by_cases h : i.val < 145452
      case pos =>
        by_cases h : i.val < 145446
        case pos =>
          by_cases h : i.val < 145443
          case pos =>
            by_cases h : i.val < 145441
            case pos =>
              have hir : i = (145440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145440
            case neg =>
              by_cases h : i.val < 145442
              case pos =>
                have hir : i = (145441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145441
              case neg =>
                have hir : i = (145442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145442
          case neg =>
            by_cases h : i.val < 145444
            case pos =>
              have hir : i = (145443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145443
            case neg =>
              by_cases h : i.val < 145445
              case pos =>
                have hir : i = (145444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145444
              case neg =>
                have hir : i = (145445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145445
        case neg =>
          by_cases h : i.val < 145449
          case pos =>
            by_cases h : i.val < 145447
            case pos =>
              have hir : i = (145446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145446
            case neg =>
              by_cases h : i.val < 145448
              case pos =>
                have hir : i = (145447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145447
              case neg =>
                have hir : i = (145448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145448
          case neg =>
            by_cases h : i.val < 145450
            case pos =>
              have hir : i = (145449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145449
            case neg =>
              by_cases h : i.val < 145451
              case pos =>
                have hir : i = (145450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145450
              case neg =>
                have hir : i = (145451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145451
      case neg =>
        by_cases h : i.val < 145458
        case pos =>
          by_cases h : i.val < 145455
          case pos =>
            by_cases h : i.val < 145453
            case pos =>
              have hir : i = (145452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145452
            case neg =>
              by_cases h : i.val < 145454
              case pos =>
                have hir : i = (145453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145453
              case neg =>
                have hir : i = (145454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145454
          case neg =>
            by_cases h : i.val < 145456
            case pos =>
              have hir : i = (145455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145455
            case neg =>
              by_cases h : i.val < 145457
              case pos =>
                have hir : i = (145456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145456
              case neg =>
                have hir : i = (145457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145457
        case neg =>
          by_cases h : i.val < 145461
          case pos =>
            by_cases h : i.val < 145459
            case pos =>
              have hir : i = (145458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145458
            case neg =>
              by_cases h : i.val < 145460
              case pos =>
                have hir : i = (145459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145459
              case neg =>
                have hir : i = (145460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145460
          case neg =>
            by_cases h : i.val < 145463
            case pos =>
              by_cases h : i.val < 145462
              case pos =>
                have hir : i = (145461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145461
              case neg =>
                have hir : i = (145462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145462
            case neg =>
              by_cases h : i.val < 145464
              case pos =>
                have hir : i = (145463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145463
              case neg =>
                have hir : i = (145464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145464
    case neg =>
      by_cases h : i.val < 145477
      case pos =>
        by_cases h : i.val < 145471
        case pos =>
          by_cases h : i.val < 145468
          case pos =>
            by_cases h : i.val < 145466
            case pos =>
              have hir : i = (145465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145465
            case neg =>
              by_cases h : i.val < 145467
              case pos =>
                have hir : i = (145466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145466
              case neg =>
                have hir : i = (145467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145467
          case neg =>
            by_cases h : i.val < 145469
            case pos =>
              have hir : i = (145468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145468
            case neg =>
              by_cases h : i.val < 145470
              case pos =>
                have hir : i = (145469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145469
              case neg =>
                have hir : i = (145470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145470
        case neg =>
          by_cases h : i.val < 145474
          case pos =>
            by_cases h : i.val < 145472
            case pos =>
              have hir : i = (145471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145471
            case neg =>
              by_cases h : i.val < 145473
              case pos =>
                have hir : i = (145472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145472
              case neg =>
                have hir : i = (145473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145473
          case neg =>
            by_cases h : i.val < 145475
            case pos =>
              have hir : i = (145474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145474
            case neg =>
              by_cases h : i.val < 145476
              case pos =>
                have hir : i = (145475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145475
              case neg =>
                have hir : i = (145476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145476
      case neg =>
        by_cases h : i.val < 145483
        case pos =>
          by_cases h : i.val < 145480
          case pos =>
            by_cases h : i.val < 145478
            case pos =>
              have hir : i = (145477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145477
            case neg =>
              by_cases h : i.val < 145479
              case pos =>
                have hir : i = (145478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145478
              case neg =>
                have hir : i = (145479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145479
          case neg =>
            by_cases h : i.val < 145481
            case pos =>
              have hir : i = (145480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145480
            case neg =>
              by_cases h : i.val < 145482
              case pos =>
                have hir : i = (145481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145481
              case neg =>
                have hir : i = (145482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145482
        case neg =>
          by_cases h : i.val < 145486
          case pos =>
            by_cases h : i.val < 145484
            case pos =>
              have hir : i = (145483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145483
            case neg =>
              by_cases h : i.val < 145485
              case pos =>
                have hir : i = (145484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145484
              case neg =>
                have hir : i = (145485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145485
          case neg =>
            by_cases h : i.val < 145488
            case pos =>
              by_cases h : i.val < 145487
              case pos =>
                have hir : i = (145486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145486
              case neg =>
                have hir : i = (145487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145487
            case neg =>
              by_cases h : i.val < 145489
              case pos =>
                have hir : i = (145488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145488
              case neg =>
                have hir : i = (145489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145489
  case neg =>
    by_cases h : i.val < 145515
    case pos =>
      by_cases h : i.val < 145502
      case pos =>
        by_cases h : i.val < 145496
        case pos =>
          by_cases h : i.val < 145493
          case pos =>
            by_cases h : i.val < 145491
            case pos =>
              have hir : i = (145490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145490
            case neg =>
              by_cases h : i.val < 145492
              case pos =>
                have hir : i = (145491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145491
              case neg =>
                have hir : i = (145492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145492
          case neg =>
            by_cases h : i.val < 145494
            case pos =>
              have hir : i = (145493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145493
            case neg =>
              by_cases h : i.val < 145495
              case pos =>
                have hir : i = (145494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145494
              case neg =>
                have hir : i = (145495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145495
        case neg =>
          by_cases h : i.val < 145499
          case pos =>
            by_cases h : i.val < 145497
            case pos =>
              have hir : i = (145496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145496
            case neg =>
              by_cases h : i.val < 145498
              case pos =>
                have hir : i = (145497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145497
              case neg =>
                have hir : i = (145498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145498
          case neg =>
            by_cases h : i.val < 145500
            case pos =>
              have hir : i = (145499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145499
            case neg =>
              by_cases h : i.val < 145501
              case pos =>
                have hir : i = (145500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145500
              case neg =>
                have hir : i = (145501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145501
      case neg =>
        by_cases h : i.val < 145508
        case pos =>
          by_cases h : i.val < 145505
          case pos =>
            by_cases h : i.val < 145503
            case pos =>
              have hir : i = (145502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145502
            case neg =>
              by_cases h : i.val < 145504
              case pos =>
                have hir : i = (145503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145503
              case neg =>
                have hir : i = (145504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145504
          case neg =>
            by_cases h : i.val < 145506
            case pos =>
              have hir : i = (145505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145505
            case neg =>
              by_cases h : i.val < 145507
              case pos =>
                have hir : i = (145506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145506
              case neg =>
                have hir : i = (145507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145507
        case neg =>
          by_cases h : i.val < 145511
          case pos =>
            by_cases h : i.val < 145509
            case pos =>
              have hir : i = (145508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145508
            case neg =>
              by_cases h : i.val < 145510
              case pos =>
                have hir : i = (145509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145509
              case neg =>
                have hir : i = (145510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145510
          case neg =>
            by_cases h : i.val < 145513
            case pos =>
              by_cases h : i.val < 145512
              case pos =>
                have hir : i = (145511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145511
              case neg =>
                have hir : i = (145512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145512
            case neg =>
              by_cases h : i.val < 145514
              case pos =>
                have hir : i = (145513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145513
              case neg =>
                have hir : i = (145514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145514
    case neg =>
      by_cases h : i.val < 145527
      case pos =>
        by_cases h : i.val < 145521
        case pos =>
          by_cases h : i.val < 145518
          case pos =>
            by_cases h : i.val < 145516
            case pos =>
              have hir : i = (145515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145515
            case neg =>
              by_cases h : i.val < 145517
              case pos =>
                have hir : i = (145516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145516
              case neg =>
                have hir : i = (145517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145517
          case neg =>
            by_cases h : i.val < 145519
            case pos =>
              have hir : i = (145518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145518
            case neg =>
              by_cases h : i.val < 145520
              case pos =>
                have hir : i = (145519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145519
              case neg =>
                have hir : i = (145520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145520
        case neg =>
          by_cases h : i.val < 145524
          case pos =>
            by_cases h : i.val < 145522
            case pos =>
              have hir : i = (145521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145521
            case neg =>
              by_cases h : i.val < 145523
              case pos =>
                have hir : i = (145522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145522
              case neg =>
                have hir : i = (145523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145523
          case neg =>
            by_cases h : i.val < 145525
            case pos =>
              have hir : i = (145524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145524
            case neg =>
              by_cases h : i.val < 145526
              case pos =>
                have hir : i = (145525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145525
              case neg =>
                have hir : i = (145526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145526
      case neg =>
        by_cases h : i.val < 145533
        case pos =>
          by_cases h : i.val < 145530
          case pos =>
            by_cases h : i.val < 145528
            case pos =>
              have hir : i = (145527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145527
            case neg =>
              by_cases h : i.val < 145529
              case pos =>
                have hir : i = (145528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145528
              case neg =>
                have hir : i = (145529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145529
          case neg =>
            by_cases h : i.val < 145531
            case pos =>
              have hir : i = (145530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145530
            case neg =>
              by_cases h : i.val < 145532
              case pos =>
                have hir : i = (145531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145531
              case neg =>
                have hir : i = (145532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145532
        case neg =>
          by_cases h : i.val < 145536
          case pos =>
            by_cases h : i.val < 145534
            case pos =>
              have hir : i = (145533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145533
            case neg =>
              by_cases h : i.val < 145535
              case pos =>
                have hir : i = (145534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145534
              case neg =>
                have hir : i = (145535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145535
          case neg =>
            by_cases h : i.val < 145538
            case pos =>
              by_cases h : i.val < 145537
              case pos =>
                have hir : i = (145536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145536
              case neg =>
                have hir : i = (145537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145537
            case neg =>
              by_cases h : i.val < 145539
              case pos =>
                have hir : i = (145538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145538
              case neg =>
                have hir : i = (145539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I118

/-- The complete scalar relation interval [145540,145640). -/
theorem I119 (i : Fin 149155) (hlo : 145540 ≤ i.val) (hhi : i.val < 145640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 145590
  case pos =>
    by_cases h : i.val < 145565
    case pos =>
      by_cases h : i.val < 145552
      case pos =>
        by_cases h : i.val < 145546
        case pos =>
          by_cases h : i.val < 145543
          case pos =>
            by_cases h : i.val < 145541
            case pos =>
              have hir : i = (145540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145540
            case neg =>
              by_cases h : i.val < 145542
              case pos =>
                have hir : i = (145541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145541
              case neg =>
                have hir : i = (145542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145542
          case neg =>
            by_cases h : i.val < 145544
            case pos =>
              have hir : i = (145543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145543
            case neg =>
              by_cases h : i.val < 145545
              case pos =>
                have hir : i = (145544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145544
              case neg =>
                have hir : i = (145545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145545
        case neg =>
          by_cases h : i.val < 145549
          case pos =>
            by_cases h : i.val < 145547
            case pos =>
              have hir : i = (145546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145546
            case neg =>
              by_cases h : i.val < 145548
              case pos =>
                have hir : i = (145547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145547
              case neg =>
                have hir : i = (145548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145548
          case neg =>
            by_cases h : i.val < 145550
            case pos =>
              have hir : i = (145549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145549
            case neg =>
              by_cases h : i.val < 145551
              case pos =>
                have hir : i = (145550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145550
              case neg =>
                have hir : i = (145551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145551
      case neg =>
        by_cases h : i.val < 145558
        case pos =>
          by_cases h : i.val < 145555
          case pos =>
            by_cases h : i.val < 145553
            case pos =>
              have hir : i = (145552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145552
            case neg =>
              by_cases h : i.val < 145554
              case pos =>
                have hir : i = (145553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145553
              case neg =>
                have hir : i = (145554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145554
          case neg =>
            by_cases h : i.val < 145556
            case pos =>
              have hir : i = (145555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145555
            case neg =>
              by_cases h : i.val < 145557
              case pos =>
                have hir : i = (145556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145556
              case neg =>
                have hir : i = (145557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145557
        case neg =>
          by_cases h : i.val < 145561
          case pos =>
            by_cases h : i.val < 145559
            case pos =>
              have hir : i = (145558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145558
            case neg =>
              by_cases h : i.val < 145560
              case pos =>
                have hir : i = (145559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145559
              case neg =>
                have hir : i = (145560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145560
          case neg =>
            by_cases h : i.val < 145563
            case pos =>
              by_cases h : i.val < 145562
              case pos =>
                have hir : i = (145561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145561
              case neg =>
                have hir : i = (145562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145562
            case neg =>
              by_cases h : i.val < 145564
              case pos =>
                have hir : i = (145563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145563
              case neg =>
                have hir : i = (145564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145564
    case neg =>
      by_cases h : i.val < 145577
      case pos =>
        by_cases h : i.val < 145571
        case pos =>
          by_cases h : i.val < 145568
          case pos =>
            by_cases h : i.val < 145566
            case pos =>
              have hir : i = (145565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145565
            case neg =>
              by_cases h : i.val < 145567
              case pos =>
                have hir : i = (145566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145566
              case neg =>
                have hir : i = (145567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145567
          case neg =>
            by_cases h : i.val < 145569
            case pos =>
              have hir : i = (145568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145568
            case neg =>
              by_cases h : i.val < 145570
              case pos =>
                have hir : i = (145569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145569
              case neg =>
                have hir : i = (145570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145570
        case neg =>
          by_cases h : i.val < 145574
          case pos =>
            by_cases h : i.val < 145572
            case pos =>
              have hir : i = (145571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145571
            case neg =>
              by_cases h : i.val < 145573
              case pos =>
                have hir : i = (145572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145572
              case neg =>
                have hir : i = (145573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145573
          case neg =>
            by_cases h : i.val < 145575
            case pos =>
              have hir : i = (145574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145574
            case neg =>
              by_cases h : i.val < 145576
              case pos =>
                have hir : i = (145575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145575
              case neg =>
                have hir : i = (145576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145576
      case neg =>
        by_cases h : i.val < 145583
        case pos =>
          by_cases h : i.val < 145580
          case pos =>
            by_cases h : i.val < 145578
            case pos =>
              have hir : i = (145577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145577
            case neg =>
              by_cases h : i.val < 145579
              case pos =>
                have hir : i = (145578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145578
              case neg =>
                have hir : i = (145579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145579
          case neg =>
            by_cases h : i.val < 145581
            case pos =>
              have hir : i = (145580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145580
            case neg =>
              by_cases h : i.val < 145582
              case pos =>
                have hir : i = (145581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145581
              case neg =>
                have hir : i = (145582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145582
        case neg =>
          by_cases h : i.val < 145586
          case pos =>
            by_cases h : i.val < 145584
            case pos =>
              have hir : i = (145583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145583
            case neg =>
              by_cases h : i.val < 145585
              case pos =>
                have hir : i = (145584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145584
              case neg =>
                have hir : i = (145585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145585
          case neg =>
            by_cases h : i.val < 145588
            case pos =>
              by_cases h : i.val < 145587
              case pos =>
                have hir : i = (145586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145586
              case neg =>
                have hir : i = (145587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145587
            case neg =>
              by_cases h : i.val < 145589
              case pos =>
                have hir : i = (145588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145588
              case neg =>
                have hir : i = (145589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145589
  case neg =>
    by_cases h : i.val < 145615
    case pos =>
      by_cases h : i.val < 145602
      case pos =>
        by_cases h : i.val < 145596
        case pos =>
          by_cases h : i.val < 145593
          case pos =>
            by_cases h : i.val < 145591
            case pos =>
              have hir : i = (145590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145590
            case neg =>
              by_cases h : i.val < 145592
              case pos =>
                have hir : i = (145591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145591
              case neg =>
                have hir : i = (145592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145592
          case neg =>
            by_cases h : i.val < 145594
            case pos =>
              have hir : i = (145593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145593
            case neg =>
              by_cases h : i.val < 145595
              case pos =>
                have hir : i = (145594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145594
              case neg =>
                have hir : i = (145595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145595
        case neg =>
          by_cases h : i.val < 145599
          case pos =>
            by_cases h : i.val < 145597
            case pos =>
              have hir : i = (145596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145596
            case neg =>
              by_cases h : i.val < 145598
              case pos =>
                have hir : i = (145597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145597
              case neg =>
                have hir : i = (145598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145598
          case neg =>
            by_cases h : i.val < 145600
            case pos =>
              have hir : i = (145599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145599
            case neg =>
              by_cases h : i.val < 145601
              case pos =>
                have hir : i = (145600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145600
              case neg =>
                have hir : i = (145601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145601
      case neg =>
        by_cases h : i.val < 145608
        case pos =>
          by_cases h : i.val < 145605
          case pos =>
            by_cases h : i.val < 145603
            case pos =>
              have hir : i = (145602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145602
            case neg =>
              by_cases h : i.val < 145604
              case pos =>
                have hir : i = (145603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145603
              case neg =>
                have hir : i = (145604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145604
          case neg =>
            by_cases h : i.val < 145606
            case pos =>
              have hir : i = (145605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145605
            case neg =>
              by_cases h : i.val < 145607
              case pos =>
                have hir : i = (145606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145606
              case neg =>
                have hir : i = (145607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145607
        case neg =>
          by_cases h : i.val < 145611
          case pos =>
            by_cases h : i.val < 145609
            case pos =>
              have hir : i = (145608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145608
            case neg =>
              by_cases h : i.val < 145610
              case pos =>
                have hir : i = (145609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145609
              case neg =>
                have hir : i = (145610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145610
          case neg =>
            by_cases h : i.val < 145613
            case pos =>
              by_cases h : i.val < 145612
              case pos =>
                have hir : i = (145611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145611
              case neg =>
                have hir : i = (145612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145612
            case neg =>
              by_cases h : i.val < 145614
              case pos =>
                have hir : i = (145613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145613
              case neg =>
                have hir : i = (145614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145614
    case neg =>
      by_cases h : i.val < 145627
      case pos =>
        by_cases h : i.val < 145621
        case pos =>
          by_cases h : i.val < 145618
          case pos =>
            by_cases h : i.val < 145616
            case pos =>
              have hir : i = (145615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145615
            case neg =>
              by_cases h : i.val < 145617
              case pos =>
                have hir : i = (145616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145616
              case neg =>
                have hir : i = (145617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145617
          case neg =>
            by_cases h : i.val < 145619
            case pos =>
              have hir : i = (145618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145618
            case neg =>
              by_cases h : i.val < 145620
              case pos =>
                have hir : i = (145619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145619
              case neg =>
                have hir : i = (145620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145620
        case neg =>
          by_cases h : i.val < 145624
          case pos =>
            by_cases h : i.val < 145622
            case pos =>
              have hir : i = (145621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145621
            case neg =>
              by_cases h : i.val < 145623
              case pos =>
                have hir : i = (145622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145622
              case neg =>
                have hir : i = (145623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145623
          case neg =>
            by_cases h : i.val < 145625
            case pos =>
              have hir : i = (145624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145624
            case neg =>
              by_cases h : i.val < 145626
              case pos =>
                have hir : i = (145625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145625
              case neg =>
                have hir : i = (145626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145626
      case neg =>
        by_cases h : i.val < 145633
        case pos =>
          by_cases h : i.val < 145630
          case pos =>
            by_cases h : i.val < 145628
            case pos =>
              have hir : i = (145627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145627
            case neg =>
              by_cases h : i.val < 145629
              case pos =>
                have hir : i = (145628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145628
              case neg =>
                have hir : i = (145629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145629
          case neg =>
            by_cases h : i.val < 145631
            case pos =>
              have hir : i = (145630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145630
            case neg =>
              by_cases h : i.val < 145632
              case pos =>
                have hir : i = (145631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145631
              case neg =>
                have hir : i = (145632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145632
        case neg =>
          by_cases h : i.val < 145636
          case pos =>
            by_cases h : i.val < 145634
            case pos =>
              have hir : i = (145633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_145633
            case neg =>
              by_cases h : i.val < 145635
              case pos =>
                have hir : i = (145634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145634
              case neg =>
                have hir : i = (145635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145635
          case neg =>
            by_cases h : i.val < 145638
            case pos =>
              by_cases h : i.val < 145637
              case pos =>
                have hir : i = (145636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145636
              case neg =>
                have hir : i = (145637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145637
            case neg =>
              by_cases h : i.val < 145639
              case pos =>
                have hir : i = (145638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145638
              case neg =>
                have hir : i = (145639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_145639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I119

end Elkies28.K28ScalarFactorization.Intervals
