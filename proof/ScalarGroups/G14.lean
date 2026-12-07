import ScalarRows.H139
import ScalarRows.H140
import ScalarRows.H141
import ScalarRows.H142
import ScalarRows.H143
import ScalarRows.H144
import ScalarRows.H145
import ScalarRows.H146
import ScalarRows.H147
import ScalarRows.H148
import ScalarRows.H149

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [147640,147740). -/
theorem I140 (i : Fin 149155) (hlo : 147640 ≤ i.val) (hhi : i.val < 147740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 147690
  case pos =>
    by_cases h : i.val < 147665
    case pos =>
      by_cases h : i.val < 147652
      case pos =>
        by_cases h : i.val < 147646
        case pos =>
          by_cases h : i.val < 147643
          case pos =>
            by_cases h : i.val < 147641
            case pos =>
              have hir : i = (147640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147640
            case neg =>
              by_cases h : i.val < 147642
              case pos =>
                have hir : i = (147641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147641
              case neg =>
                have hir : i = (147642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147642
          case neg =>
            by_cases h : i.val < 147644
            case pos =>
              have hir : i = (147643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147643
            case neg =>
              by_cases h : i.val < 147645
              case pos =>
                have hir : i = (147644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147644
              case neg =>
                have hir : i = (147645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147645
        case neg =>
          by_cases h : i.val < 147649
          case pos =>
            by_cases h : i.val < 147647
            case pos =>
              have hir : i = (147646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147646
            case neg =>
              by_cases h : i.val < 147648
              case pos =>
                have hir : i = (147647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147647
              case neg =>
                have hir : i = (147648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147648
          case neg =>
            by_cases h : i.val < 147650
            case pos =>
              have hir : i = (147649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147649
            case neg =>
              by_cases h : i.val < 147651
              case pos =>
                have hir : i = (147650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147650
              case neg =>
                have hir : i = (147651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147651
      case neg =>
        by_cases h : i.val < 147658
        case pos =>
          by_cases h : i.val < 147655
          case pos =>
            by_cases h : i.val < 147653
            case pos =>
              have hir : i = (147652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147652
            case neg =>
              by_cases h : i.val < 147654
              case pos =>
                have hir : i = (147653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147653
              case neg =>
                have hir : i = (147654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147654
          case neg =>
            by_cases h : i.val < 147656
            case pos =>
              have hir : i = (147655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147655
            case neg =>
              by_cases h : i.val < 147657
              case pos =>
                have hir : i = (147656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147656
              case neg =>
                have hir : i = (147657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147657
        case neg =>
          by_cases h : i.val < 147661
          case pos =>
            by_cases h : i.val < 147659
            case pos =>
              have hir : i = (147658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147658
            case neg =>
              by_cases h : i.val < 147660
              case pos =>
                have hir : i = (147659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147659
              case neg =>
                have hir : i = (147660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147660
          case neg =>
            by_cases h : i.val < 147663
            case pos =>
              by_cases h : i.val < 147662
              case pos =>
                have hir : i = (147661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147661
              case neg =>
                have hir : i = (147662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147662
            case neg =>
              by_cases h : i.val < 147664
              case pos =>
                have hir : i = (147663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147663
              case neg =>
                have hir : i = (147664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147664
    case neg =>
      by_cases h : i.val < 147677
      case pos =>
        by_cases h : i.val < 147671
        case pos =>
          by_cases h : i.val < 147668
          case pos =>
            by_cases h : i.val < 147666
            case pos =>
              have hir : i = (147665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147665
            case neg =>
              by_cases h : i.val < 147667
              case pos =>
                have hir : i = (147666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147666
              case neg =>
                have hir : i = (147667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147667
          case neg =>
            by_cases h : i.val < 147669
            case pos =>
              have hir : i = (147668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147668
            case neg =>
              by_cases h : i.val < 147670
              case pos =>
                have hir : i = (147669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147669
              case neg =>
                have hir : i = (147670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147670
        case neg =>
          by_cases h : i.val < 147674
          case pos =>
            by_cases h : i.val < 147672
            case pos =>
              have hir : i = (147671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147671
            case neg =>
              by_cases h : i.val < 147673
              case pos =>
                have hir : i = (147672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147672
              case neg =>
                have hir : i = (147673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147673
          case neg =>
            by_cases h : i.val < 147675
            case pos =>
              have hir : i = (147674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147674
            case neg =>
              by_cases h : i.val < 147676
              case pos =>
                have hir : i = (147675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147675
              case neg =>
                have hir : i = (147676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147676
      case neg =>
        by_cases h : i.val < 147683
        case pos =>
          by_cases h : i.val < 147680
          case pos =>
            by_cases h : i.val < 147678
            case pos =>
              have hir : i = (147677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147677
            case neg =>
              by_cases h : i.val < 147679
              case pos =>
                have hir : i = (147678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147678
              case neg =>
                have hir : i = (147679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147679
          case neg =>
            by_cases h : i.val < 147681
            case pos =>
              have hir : i = (147680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147680
            case neg =>
              by_cases h : i.val < 147682
              case pos =>
                have hir : i = (147681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147681
              case neg =>
                have hir : i = (147682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147682
        case neg =>
          by_cases h : i.val < 147686
          case pos =>
            by_cases h : i.val < 147684
            case pos =>
              have hir : i = (147683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147683
            case neg =>
              by_cases h : i.val < 147685
              case pos =>
                have hir : i = (147684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147684
              case neg =>
                have hir : i = (147685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147685
          case neg =>
            by_cases h : i.val < 147688
            case pos =>
              by_cases h : i.val < 147687
              case pos =>
                have hir : i = (147686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147686
              case neg =>
                have hir : i = (147687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147687
            case neg =>
              by_cases h : i.val < 147689
              case pos =>
                have hir : i = (147688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147688
              case neg =>
                have hir : i = (147689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147689
  case neg =>
    by_cases h : i.val < 147715
    case pos =>
      by_cases h : i.val < 147702
      case pos =>
        by_cases h : i.val < 147696
        case pos =>
          by_cases h : i.val < 147693
          case pos =>
            by_cases h : i.val < 147691
            case pos =>
              have hir : i = (147690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147690
            case neg =>
              by_cases h : i.val < 147692
              case pos =>
                have hir : i = (147691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147691
              case neg =>
                have hir : i = (147692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147692
          case neg =>
            by_cases h : i.val < 147694
            case pos =>
              have hir : i = (147693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147693
            case neg =>
              by_cases h : i.val < 147695
              case pos =>
                have hir : i = (147694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147694
              case neg =>
                have hir : i = (147695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147695
        case neg =>
          by_cases h : i.val < 147699
          case pos =>
            by_cases h : i.val < 147697
            case pos =>
              have hir : i = (147696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147696
            case neg =>
              by_cases h : i.val < 147698
              case pos =>
                have hir : i = (147697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147697
              case neg =>
                have hir : i = (147698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147698
          case neg =>
            by_cases h : i.val < 147700
            case pos =>
              have hir : i = (147699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147699
            case neg =>
              by_cases h : i.val < 147701
              case pos =>
                have hir : i = (147700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147700
              case neg =>
                have hir : i = (147701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147701
      case neg =>
        by_cases h : i.val < 147708
        case pos =>
          by_cases h : i.val < 147705
          case pos =>
            by_cases h : i.val < 147703
            case pos =>
              have hir : i = (147702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147702
            case neg =>
              by_cases h : i.val < 147704
              case pos =>
                have hir : i = (147703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147703
              case neg =>
                have hir : i = (147704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147704
          case neg =>
            by_cases h : i.val < 147706
            case pos =>
              have hir : i = (147705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147705
            case neg =>
              by_cases h : i.val < 147707
              case pos =>
                have hir : i = (147706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147706
              case neg =>
                have hir : i = (147707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147707
        case neg =>
          by_cases h : i.val < 147711
          case pos =>
            by_cases h : i.val < 147709
            case pos =>
              have hir : i = (147708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147708
            case neg =>
              by_cases h : i.val < 147710
              case pos =>
                have hir : i = (147709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147709
              case neg =>
                have hir : i = (147710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147710
          case neg =>
            by_cases h : i.val < 147713
            case pos =>
              by_cases h : i.val < 147712
              case pos =>
                have hir : i = (147711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147711
              case neg =>
                have hir : i = (147712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147712
            case neg =>
              by_cases h : i.val < 147714
              case pos =>
                have hir : i = (147713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147713
              case neg =>
                have hir : i = (147714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147714
    case neg =>
      by_cases h : i.val < 147727
      case pos =>
        by_cases h : i.val < 147721
        case pos =>
          by_cases h : i.val < 147718
          case pos =>
            by_cases h : i.val < 147716
            case pos =>
              have hir : i = (147715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147715
            case neg =>
              by_cases h : i.val < 147717
              case pos =>
                have hir : i = (147716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147716
              case neg =>
                have hir : i = (147717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147717
          case neg =>
            by_cases h : i.val < 147719
            case pos =>
              have hir : i = (147718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147718
            case neg =>
              by_cases h : i.val < 147720
              case pos =>
                have hir : i = (147719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147719
              case neg =>
                have hir : i = (147720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147720
        case neg =>
          by_cases h : i.val < 147724
          case pos =>
            by_cases h : i.val < 147722
            case pos =>
              have hir : i = (147721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147721
            case neg =>
              by_cases h : i.val < 147723
              case pos =>
                have hir : i = (147722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147722
              case neg =>
                have hir : i = (147723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147723
          case neg =>
            by_cases h : i.val < 147725
            case pos =>
              have hir : i = (147724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147724
            case neg =>
              by_cases h : i.val < 147726
              case pos =>
                have hir : i = (147725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147725
              case neg =>
                have hir : i = (147726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147726
      case neg =>
        by_cases h : i.val < 147733
        case pos =>
          by_cases h : i.val < 147730
          case pos =>
            by_cases h : i.val < 147728
            case pos =>
              have hir : i = (147727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147727
            case neg =>
              by_cases h : i.val < 147729
              case pos =>
                have hir : i = (147728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147728
              case neg =>
                have hir : i = (147729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147729
          case neg =>
            by_cases h : i.val < 147731
            case pos =>
              have hir : i = (147730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147730
            case neg =>
              by_cases h : i.val < 147732
              case pos =>
                have hir : i = (147731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147731
              case neg =>
                have hir : i = (147732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147732
        case neg =>
          by_cases h : i.val < 147736
          case pos =>
            by_cases h : i.val < 147734
            case pos =>
              have hir : i = (147733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147733
            case neg =>
              by_cases h : i.val < 147735
              case pos =>
                have hir : i = (147734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147734
              case neg =>
                have hir : i = (147735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147735
          case neg =>
            by_cases h : i.val < 147738
            case pos =>
              by_cases h : i.val < 147737
              case pos =>
                have hir : i = (147736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147736
              case neg =>
                have hir : i = (147737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147737
            case neg =>
              by_cases h : i.val < 147739
              case pos =>
                have hir : i = (147738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147738
              case neg =>
                have hir : i = (147739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I140

/-- The complete scalar relation interval [147740,147840). -/
theorem I141 (i : Fin 149155) (hlo : 147740 ≤ i.val) (hhi : i.val < 147840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 147790
  case pos =>
    by_cases h : i.val < 147765
    case pos =>
      by_cases h : i.val < 147752
      case pos =>
        by_cases h : i.val < 147746
        case pos =>
          by_cases h : i.val < 147743
          case pos =>
            by_cases h : i.val < 147741
            case pos =>
              have hir : i = (147740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147740
            case neg =>
              by_cases h : i.val < 147742
              case pos =>
                have hir : i = (147741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147741
              case neg =>
                have hir : i = (147742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147742
          case neg =>
            by_cases h : i.val < 147744
            case pos =>
              have hir : i = (147743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147743
            case neg =>
              by_cases h : i.val < 147745
              case pos =>
                have hir : i = (147744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147744
              case neg =>
                have hir : i = (147745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147745
        case neg =>
          by_cases h : i.val < 147749
          case pos =>
            by_cases h : i.val < 147747
            case pos =>
              have hir : i = (147746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147746
            case neg =>
              by_cases h : i.val < 147748
              case pos =>
                have hir : i = (147747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147747
              case neg =>
                have hir : i = (147748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147748
          case neg =>
            by_cases h : i.val < 147750
            case pos =>
              have hir : i = (147749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147749
            case neg =>
              by_cases h : i.val < 147751
              case pos =>
                have hir : i = (147750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147750
              case neg =>
                have hir : i = (147751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147751
      case neg =>
        by_cases h : i.val < 147758
        case pos =>
          by_cases h : i.val < 147755
          case pos =>
            by_cases h : i.val < 147753
            case pos =>
              have hir : i = (147752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147752
            case neg =>
              by_cases h : i.val < 147754
              case pos =>
                have hir : i = (147753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147753
              case neg =>
                have hir : i = (147754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147754
          case neg =>
            by_cases h : i.val < 147756
            case pos =>
              have hir : i = (147755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147755
            case neg =>
              by_cases h : i.val < 147757
              case pos =>
                have hir : i = (147756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147756
              case neg =>
                have hir : i = (147757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147757
        case neg =>
          by_cases h : i.val < 147761
          case pos =>
            by_cases h : i.val < 147759
            case pos =>
              have hir : i = (147758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147758
            case neg =>
              by_cases h : i.val < 147760
              case pos =>
                have hir : i = (147759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147759
              case neg =>
                have hir : i = (147760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147760
          case neg =>
            by_cases h : i.val < 147763
            case pos =>
              by_cases h : i.val < 147762
              case pos =>
                have hir : i = (147761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147761
              case neg =>
                have hir : i = (147762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147762
            case neg =>
              by_cases h : i.val < 147764
              case pos =>
                have hir : i = (147763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147763
              case neg =>
                have hir : i = (147764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147764
    case neg =>
      by_cases h : i.val < 147777
      case pos =>
        by_cases h : i.val < 147771
        case pos =>
          by_cases h : i.val < 147768
          case pos =>
            by_cases h : i.val < 147766
            case pos =>
              have hir : i = (147765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147765
            case neg =>
              by_cases h : i.val < 147767
              case pos =>
                have hir : i = (147766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147766
              case neg =>
                have hir : i = (147767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147767
          case neg =>
            by_cases h : i.val < 147769
            case pos =>
              have hir : i = (147768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147768
            case neg =>
              by_cases h : i.val < 147770
              case pos =>
                have hir : i = (147769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147769
              case neg =>
                have hir : i = (147770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147770
        case neg =>
          by_cases h : i.val < 147774
          case pos =>
            by_cases h : i.val < 147772
            case pos =>
              have hir : i = (147771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147771
            case neg =>
              by_cases h : i.val < 147773
              case pos =>
                have hir : i = (147772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147772
              case neg =>
                have hir : i = (147773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147773
          case neg =>
            by_cases h : i.val < 147775
            case pos =>
              have hir : i = (147774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147774
            case neg =>
              by_cases h : i.val < 147776
              case pos =>
                have hir : i = (147775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147775
              case neg =>
                have hir : i = (147776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147776
      case neg =>
        by_cases h : i.val < 147783
        case pos =>
          by_cases h : i.val < 147780
          case pos =>
            by_cases h : i.val < 147778
            case pos =>
              have hir : i = (147777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147777
            case neg =>
              by_cases h : i.val < 147779
              case pos =>
                have hir : i = (147778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147778
              case neg =>
                have hir : i = (147779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147779
          case neg =>
            by_cases h : i.val < 147781
            case pos =>
              have hir : i = (147780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147780
            case neg =>
              by_cases h : i.val < 147782
              case pos =>
                have hir : i = (147781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147781
              case neg =>
                have hir : i = (147782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147782
        case neg =>
          by_cases h : i.val < 147786
          case pos =>
            by_cases h : i.val < 147784
            case pos =>
              have hir : i = (147783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147783
            case neg =>
              by_cases h : i.val < 147785
              case pos =>
                have hir : i = (147784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147784
              case neg =>
                have hir : i = (147785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147785
          case neg =>
            by_cases h : i.val < 147788
            case pos =>
              by_cases h : i.val < 147787
              case pos =>
                have hir : i = (147786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147786
              case neg =>
                have hir : i = (147787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147787
            case neg =>
              by_cases h : i.val < 147789
              case pos =>
                have hir : i = (147788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147788
              case neg =>
                have hir : i = (147789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147789
  case neg =>
    by_cases h : i.val < 147815
    case pos =>
      by_cases h : i.val < 147802
      case pos =>
        by_cases h : i.val < 147796
        case pos =>
          by_cases h : i.val < 147793
          case pos =>
            by_cases h : i.val < 147791
            case pos =>
              have hir : i = (147790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147790
            case neg =>
              by_cases h : i.val < 147792
              case pos =>
                have hir : i = (147791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147791
              case neg =>
                have hir : i = (147792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147792
          case neg =>
            by_cases h : i.val < 147794
            case pos =>
              have hir : i = (147793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147793
            case neg =>
              by_cases h : i.val < 147795
              case pos =>
                have hir : i = (147794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147794
              case neg =>
                have hir : i = (147795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147795
        case neg =>
          by_cases h : i.val < 147799
          case pos =>
            by_cases h : i.val < 147797
            case pos =>
              have hir : i = (147796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147796
            case neg =>
              by_cases h : i.val < 147798
              case pos =>
                have hir : i = (147797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147797
              case neg =>
                have hir : i = (147798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147798
          case neg =>
            by_cases h : i.val < 147800
            case pos =>
              have hir : i = (147799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147799
            case neg =>
              by_cases h : i.val < 147801
              case pos =>
                have hir : i = (147800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147800
              case neg =>
                have hir : i = (147801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147801
      case neg =>
        by_cases h : i.val < 147808
        case pos =>
          by_cases h : i.val < 147805
          case pos =>
            by_cases h : i.val < 147803
            case pos =>
              have hir : i = (147802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147802
            case neg =>
              by_cases h : i.val < 147804
              case pos =>
                have hir : i = (147803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147803
              case neg =>
                have hir : i = (147804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147804
          case neg =>
            by_cases h : i.val < 147806
            case pos =>
              have hir : i = (147805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147805
            case neg =>
              by_cases h : i.val < 147807
              case pos =>
                have hir : i = (147806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147806
              case neg =>
                have hir : i = (147807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147807
        case neg =>
          by_cases h : i.val < 147811
          case pos =>
            by_cases h : i.val < 147809
            case pos =>
              have hir : i = (147808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147808
            case neg =>
              by_cases h : i.val < 147810
              case pos =>
                have hir : i = (147809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147809
              case neg =>
                have hir : i = (147810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147810
          case neg =>
            by_cases h : i.val < 147813
            case pos =>
              by_cases h : i.val < 147812
              case pos =>
                have hir : i = (147811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147811
              case neg =>
                have hir : i = (147812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147812
            case neg =>
              by_cases h : i.val < 147814
              case pos =>
                have hir : i = (147813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147813
              case neg =>
                have hir : i = (147814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147814
    case neg =>
      by_cases h : i.val < 147827
      case pos =>
        by_cases h : i.val < 147821
        case pos =>
          by_cases h : i.val < 147818
          case pos =>
            by_cases h : i.val < 147816
            case pos =>
              have hir : i = (147815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147815
            case neg =>
              by_cases h : i.val < 147817
              case pos =>
                have hir : i = (147816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147816
              case neg =>
                have hir : i = (147817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147817
          case neg =>
            by_cases h : i.val < 147819
            case pos =>
              have hir : i = (147818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147818
            case neg =>
              by_cases h : i.val < 147820
              case pos =>
                have hir : i = (147819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147819
              case neg =>
                have hir : i = (147820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147820
        case neg =>
          by_cases h : i.val < 147824
          case pos =>
            by_cases h : i.val < 147822
            case pos =>
              have hir : i = (147821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147821
            case neg =>
              by_cases h : i.val < 147823
              case pos =>
                have hir : i = (147822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147822
              case neg =>
                have hir : i = (147823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147823
          case neg =>
            by_cases h : i.val < 147825
            case pos =>
              have hir : i = (147824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147824
            case neg =>
              by_cases h : i.val < 147826
              case pos =>
                have hir : i = (147825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147825
              case neg =>
                have hir : i = (147826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147826
      case neg =>
        by_cases h : i.val < 147833
        case pos =>
          by_cases h : i.val < 147830
          case pos =>
            by_cases h : i.val < 147828
            case pos =>
              have hir : i = (147827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147827
            case neg =>
              by_cases h : i.val < 147829
              case pos =>
                have hir : i = (147828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147828
              case neg =>
                have hir : i = (147829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147829
          case neg =>
            by_cases h : i.val < 147831
            case pos =>
              have hir : i = (147830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147830
            case neg =>
              by_cases h : i.val < 147832
              case pos =>
                have hir : i = (147831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147831
              case neg =>
                have hir : i = (147832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147832
        case neg =>
          by_cases h : i.val < 147836
          case pos =>
            by_cases h : i.val < 147834
            case pos =>
              have hir : i = (147833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147833
            case neg =>
              by_cases h : i.val < 147835
              case pos =>
                have hir : i = (147834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147834
              case neg =>
                have hir : i = (147835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147835
          case neg =>
            by_cases h : i.val < 147838
            case pos =>
              by_cases h : i.val < 147837
              case pos =>
                have hir : i = (147836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147836
              case neg =>
                have hir : i = (147837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147837
            case neg =>
              by_cases h : i.val < 147839
              case pos =>
                have hir : i = (147838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147838
              case neg =>
                have hir : i = (147839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I141

/-- The complete scalar relation interval [147840,147940). -/
theorem I142 (i : Fin 149155) (hlo : 147840 ≤ i.val) (hhi : i.val < 147940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 147890
  case pos =>
    by_cases h : i.val < 147865
    case pos =>
      by_cases h : i.val < 147852
      case pos =>
        by_cases h : i.val < 147846
        case pos =>
          by_cases h : i.val < 147843
          case pos =>
            by_cases h : i.val < 147841
            case pos =>
              have hir : i = (147840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147840
            case neg =>
              by_cases h : i.val < 147842
              case pos =>
                have hir : i = (147841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147841
              case neg =>
                have hir : i = (147842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147842
          case neg =>
            by_cases h : i.val < 147844
            case pos =>
              have hir : i = (147843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147843
            case neg =>
              by_cases h : i.val < 147845
              case pos =>
                have hir : i = (147844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147844
              case neg =>
                have hir : i = (147845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147845
        case neg =>
          by_cases h : i.val < 147849
          case pos =>
            by_cases h : i.val < 147847
            case pos =>
              have hir : i = (147846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147846
            case neg =>
              by_cases h : i.val < 147848
              case pos =>
                have hir : i = (147847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147847
              case neg =>
                have hir : i = (147848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147848
          case neg =>
            by_cases h : i.val < 147850
            case pos =>
              have hir : i = (147849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147849
            case neg =>
              by_cases h : i.val < 147851
              case pos =>
                have hir : i = (147850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147850
              case neg =>
                have hir : i = (147851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147851
      case neg =>
        by_cases h : i.val < 147858
        case pos =>
          by_cases h : i.val < 147855
          case pos =>
            by_cases h : i.val < 147853
            case pos =>
              have hir : i = (147852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147852
            case neg =>
              by_cases h : i.val < 147854
              case pos =>
                have hir : i = (147853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147853
              case neg =>
                have hir : i = (147854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147854
          case neg =>
            by_cases h : i.val < 147856
            case pos =>
              have hir : i = (147855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147855
            case neg =>
              by_cases h : i.val < 147857
              case pos =>
                have hir : i = (147856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147856
              case neg =>
                have hir : i = (147857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147857
        case neg =>
          by_cases h : i.val < 147861
          case pos =>
            by_cases h : i.val < 147859
            case pos =>
              have hir : i = (147858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147858
            case neg =>
              by_cases h : i.val < 147860
              case pos =>
                have hir : i = (147859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147859
              case neg =>
                have hir : i = (147860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147860
          case neg =>
            by_cases h : i.val < 147863
            case pos =>
              by_cases h : i.val < 147862
              case pos =>
                have hir : i = (147861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147861
              case neg =>
                have hir : i = (147862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147862
            case neg =>
              by_cases h : i.val < 147864
              case pos =>
                have hir : i = (147863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147863
              case neg =>
                have hir : i = (147864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147864
    case neg =>
      by_cases h : i.val < 147877
      case pos =>
        by_cases h : i.val < 147871
        case pos =>
          by_cases h : i.val < 147868
          case pos =>
            by_cases h : i.val < 147866
            case pos =>
              have hir : i = (147865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147865
            case neg =>
              by_cases h : i.val < 147867
              case pos =>
                have hir : i = (147866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147866
              case neg =>
                have hir : i = (147867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147867
          case neg =>
            by_cases h : i.val < 147869
            case pos =>
              have hir : i = (147868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147868
            case neg =>
              by_cases h : i.val < 147870
              case pos =>
                have hir : i = (147869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147869
              case neg =>
                have hir : i = (147870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147870
        case neg =>
          by_cases h : i.val < 147874
          case pos =>
            by_cases h : i.val < 147872
            case pos =>
              have hir : i = (147871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147871
            case neg =>
              by_cases h : i.val < 147873
              case pos =>
                have hir : i = (147872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147872
              case neg =>
                have hir : i = (147873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147873
          case neg =>
            by_cases h : i.val < 147875
            case pos =>
              have hir : i = (147874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147874
            case neg =>
              by_cases h : i.val < 147876
              case pos =>
                have hir : i = (147875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147875
              case neg =>
                have hir : i = (147876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147876
      case neg =>
        by_cases h : i.val < 147883
        case pos =>
          by_cases h : i.val < 147880
          case pos =>
            by_cases h : i.val < 147878
            case pos =>
              have hir : i = (147877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147877
            case neg =>
              by_cases h : i.val < 147879
              case pos =>
                have hir : i = (147878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147878
              case neg =>
                have hir : i = (147879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147879
          case neg =>
            by_cases h : i.val < 147881
            case pos =>
              have hir : i = (147880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147880
            case neg =>
              by_cases h : i.val < 147882
              case pos =>
                have hir : i = (147881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147881
              case neg =>
                have hir : i = (147882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147882
        case neg =>
          by_cases h : i.val < 147886
          case pos =>
            by_cases h : i.val < 147884
            case pos =>
              have hir : i = (147883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147883
            case neg =>
              by_cases h : i.val < 147885
              case pos =>
                have hir : i = (147884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147884
              case neg =>
                have hir : i = (147885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147885
          case neg =>
            by_cases h : i.val < 147888
            case pos =>
              by_cases h : i.val < 147887
              case pos =>
                have hir : i = (147886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147886
              case neg =>
                have hir : i = (147887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147887
            case neg =>
              by_cases h : i.val < 147889
              case pos =>
                have hir : i = (147888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147888
              case neg =>
                have hir : i = (147889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147889
  case neg =>
    by_cases h : i.val < 147915
    case pos =>
      by_cases h : i.val < 147902
      case pos =>
        by_cases h : i.val < 147896
        case pos =>
          by_cases h : i.val < 147893
          case pos =>
            by_cases h : i.val < 147891
            case pos =>
              have hir : i = (147890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147890
            case neg =>
              by_cases h : i.val < 147892
              case pos =>
                have hir : i = (147891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147891
              case neg =>
                have hir : i = (147892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147892
          case neg =>
            by_cases h : i.val < 147894
            case pos =>
              have hir : i = (147893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147893
            case neg =>
              by_cases h : i.val < 147895
              case pos =>
                have hir : i = (147894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147894
              case neg =>
                have hir : i = (147895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147895
        case neg =>
          by_cases h : i.val < 147899
          case pos =>
            by_cases h : i.val < 147897
            case pos =>
              have hir : i = (147896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147896
            case neg =>
              by_cases h : i.val < 147898
              case pos =>
                have hir : i = (147897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147897
              case neg =>
                have hir : i = (147898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147898
          case neg =>
            by_cases h : i.val < 147900
            case pos =>
              have hir : i = (147899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147899
            case neg =>
              by_cases h : i.val < 147901
              case pos =>
                have hir : i = (147900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147900
              case neg =>
                have hir : i = (147901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147901
      case neg =>
        by_cases h : i.val < 147908
        case pos =>
          by_cases h : i.val < 147905
          case pos =>
            by_cases h : i.val < 147903
            case pos =>
              have hir : i = (147902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147902
            case neg =>
              by_cases h : i.val < 147904
              case pos =>
                have hir : i = (147903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147903
              case neg =>
                have hir : i = (147904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147904
          case neg =>
            by_cases h : i.val < 147906
            case pos =>
              have hir : i = (147905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147905
            case neg =>
              by_cases h : i.val < 147907
              case pos =>
                have hir : i = (147906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147906
              case neg =>
                have hir : i = (147907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147907
        case neg =>
          by_cases h : i.val < 147911
          case pos =>
            by_cases h : i.val < 147909
            case pos =>
              have hir : i = (147908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147908
            case neg =>
              by_cases h : i.val < 147910
              case pos =>
                have hir : i = (147909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147909
              case neg =>
                have hir : i = (147910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147910
          case neg =>
            by_cases h : i.val < 147913
            case pos =>
              by_cases h : i.val < 147912
              case pos =>
                have hir : i = (147911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147911
              case neg =>
                have hir : i = (147912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147912
            case neg =>
              by_cases h : i.val < 147914
              case pos =>
                have hir : i = (147913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147913
              case neg =>
                have hir : i = (147914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147914
    case neg =>
      by_cases h : i.val < 147927
      case pos =>
        by_cases h : i.val < 147921
        case pos =>
          by_cases h : i.val < 147918
          case pos =>
            by_cases h : i.val < 147916
            case pos =>
              have hir : i = (147915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147915
            case neg =>
              by_cases h : i.val < 147917
              case pos =>
                have hir : i = (147916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147916
              case neg =>
                have hir : i = (147917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147917
          case neg =>
            by_cases h : i.val < 147919
            case pos =>
              have hir : i = (147918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147918
            case neg =>
              by_cases h : i.val < 147920
              case pos =>
                have hir : i = (147919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147919
              case neg =>
                have hir : i = (147920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147920
        case neg =>
          by_cases h : i.val < 147924
          case pos =>
            by_cases h : i.val < 147922
            case pos =>
              have hir : i = (147921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147921
            case neg =>
              by_cases h : i.val < 147923
              case pos =>
                have hir : i = (147922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147922
              case neg =>
                have hir : i = (147923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147923
          case neg =>
            by_cases h : i.val < 147925
            case pos =>
              have hir : i = (147924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147924
            case neg =>
              by_cases h : i.val < 147926
              case pos =>
                have hir : i = (147925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147925
              case neg =>
                have hir : i = (147926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147926
      case neg =>
        by_cases h : i.val < 147933
        case pos =>
          by_cases h : i.val < 147930
          case pos =>
            by_cases h : i.val < 147928
            case pos =>
              have hir : i = (147927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147927
            case neg =>
              by_cases h : i.val < 147929
              case pos =>
                have hir : i = (147928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147928
              case neg =>
                have hir : i = (147929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147929
          case neg =>
            by_cases h : i.val < 147931
            case pos =>
              have hir : i = (147930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147930
            case neg =>
              by_cases h : i.val < 147932
              case pos =>
                have hir : i = (147931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147931
              case neg =>
                have hir : i = (147932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147932
        case neg =>
          by_cases h : i.val < 147936
          case pos =>
            by_cases h : i.val < 147934
            case pos =>
              have hir : i = (147933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147933
            case neg =>
              by_cases h : i.val < 147935
              case pos =>
                have hir : i = (147934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147934
              case neg =>
                have hir : i = (147935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147935
          case neg =>
            by_cases h : i.val < 147938
            case pos =>
              by_cases h : i.val < 147937
              case pos =>
                have hir : i = (147936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147936
              case neg =>
                have hir : i = (147937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147937
            case neg =>
              by_cases h : i.val < 147939
              case pos =>
                have hir : i = (147938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147938
              case neg =>
                have hir : i = (147939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I142

/-- The complete scalar relation interval [147940,148040). -/
theorem I143 (i : Fin 149155) (hlo : 147940 ≤ i.val) (hhi : i.val < 148040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 147990
  case pos =>
    by_cases h : i.val < 147965
    case pos =>
      by_cases h : i.val < 147952
      case pos =>
        by_cases h : i.val < 147946
        case pos =>
          by_cases h : i.val < 147943
          case pos =>
            by_cases h : i.val < 147941
            case pos =>
              have hir : i = (147940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147940
            case neg =>
              by_cases h : i.val < 147942
              case pos =>
                have hir : i = (147941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147941
              case neg =>
                have hir : i = (147942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147942
          case neg =>
            by_cases h : i.val < 147944
            case pos =>
              have hir : i = (147943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147943
            case neg =>
              by_cases h : i.val < 147945
              case pos =>
                have hir : i = (147944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147944
              case neg =>
                have hir : i = (147945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147945
        case neg =>
          by_cases h : i.val < 147949
          case pos =>
            by_cases h : i.val < 147947
            case pos =>
              have hir : i = (147946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147946
            case neg =>
              by_cases h : i.val < 147948
              case pos =>
                have hir : i = (147947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147947
              case neg =>
                have hir : i = (147948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147948
          case neg =>
            by_cases h : i.val < 147950
            case pos =>
              have hir : i = (147949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147949
            case neg =>
              by_cases h : i.val < 147951
              case pos =>
                have hir : i = (147950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147950
              case neg =>
                have hir : i = (147951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147951
      case neg =>
        by_cases h : i.val < 147958
        case pos =>
          by_cases h : i.val < 147955
          case pos =>
            by_cases h : i.val < 147953
            case pos =>
              have hir : i = (147952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147952
            case neg =>
              by_cases h : i.val < 147954
              case pos =>
                have hir : i = (147953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147953
              case neg =>
                have hir : i = (147954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147954
          case neg =>
            by_cases h : i.val < 147956
            case pos =>
              have hir : i = (147955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147955
            case neg =>
              by_cases h : i.val < 147957
              case pos =>
                have hir : i = (147956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147956
              case neg =>
                have hir : i = (147957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147957
        case neg =>
          by_cases h : i.val < 147961
          case pos =>
            by_cases h : i.val < 147959
            case pos =>
              have hir : i = (147958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147958
            case neg =>
              by_cases h : i.val < 147960
              case pos =>
                have hir : i = (147959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147959
              case neg =>
                have hir : i = (147960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147960
          case neg =>
            by_cases h : i.val < 147963
            case pos =>
              by_cases h : i.val < 147962
              case pos =>
                have hir : i = (147961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147961
              case neg =>
                have hir : i = (147962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147962
            case neg =>
              by_cases h : i.val < 147964
              case pos =>
                have hir : i = (147963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147963
              case neg =>
                have hir : i = (147964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147964
    case neg =>
      by_cases h : i.val < 147977
      case pos =>
        by_cases h : i.val < 147971
        case pos =>
          by_cases h : i.val < 147968
          case pos =>
            by_cases h : i.val < 147966
            case pos =>
              have hir : i = (147965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147965
            case neg =>
              by_cases h : i.val < 147967
              case pos =>
                have hir : i = (147966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147966
              case neg =>
                have hir : i = (147967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147967
          case neg =>
            by_cases h : i.val < 147969
            case pos =>
              have hir : i = (147968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147968
            case neg =>
              by_cases h : i.val < 147970
              case pos =>
                have hir : i = (147969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147969
              case neg =>
                have hir : i = (147970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147970
        case neg =>
          by_cases h : i.val < 147974
          case pos =>
            by_cases h : i.val < 147972
            case pos =>
              have hir : i = (147971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147971
            case neg =>
              by_cases h : i.val < 147973
              case pos =>
                have hir : i = (147972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147972
              case neg =>
                have hir : i = (147973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147973
          case neg =>
            by_cases h : i.val < 147975
            case pos =>
              have hir : i = (147974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147974
            case neg =>
              by_cases h : i.val < 147976
              case pos =>
                have hir : i = (147975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147975
              case neg =>
                have hir : i = (147976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147976
      case neg =>
        by_cases h : i.val < 147983
        case pos =>
          by_cases h : i.val < 147980
          case pos =>
            by_cases h : i.val < 147978
            case pos =>
              have hir : i = (147977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147977
            case neg =>
              by_cases h : i.val < 147979
              case pos =>
                have hir : i = (147978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147978
              case neg =>
                have hir : i = (147979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147979
          case neg =>
            by_cases h : i.val < 147981
            case pos =>
              have hir : i = (147980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147980
            case neg =>
              by_cases h : i.val < 147982
              case pos =>
                have hir : i = (147981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147981
              case neg =>
                have hir : i = (147982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147982
        case neg =>
          by_cases h : i.val < 147986
          case pos =>
            by_cases h : i.val < 147984
            case pos =>
              have hir : i = (147983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147983
            case neg =>
              by_cases h : i.val < 147985
              case pos =>
                have hir : i = (147984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147984
              case neg =>
                have hir : i = (147985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147985
          case neg =>
            by_cases h : i.val < 147988
            case pos =>
              by_cases h : i.val < 147987
              case pos =>
                have hir : i = (147986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147986
              case neg =>
                have hir : i = (147987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147987
            case neg =>
              by_cases h : i.val < 147989
              case pos =>
                have hir : i = (147988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147988
              case neg =>
                have hir : i = (147989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147989
  case neg =>
    by_cases h : i.val < 148015
    case pos =>
      by_cases h : i.val < 148002
      case pos =>
        by_cases h : i.val < 147996
        case pos =>
          by_cases h : i.val < 147993
          case pos =>
            by_cases h : i.val < 147991
            case pos =>
              have hir : i = (147990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147990
            case neg =>
              by_cases h : i.val < 147992
              case pos =>
                have hir : i = (147991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147991
              case neg =>
                have hir : i = (147992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147992
          case neg =>
            by_cases h : i.val < 147994
            case pos =>
              have hir : i = (147993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147993
            case neg =>
              by_cases h : i.val < 147995
              case pos =>
                have hir : i = (147994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147994
              case neg =>
                have hir : i = (147995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147995
        case neg =>
          by_cases h : i.val < 147999
          case pos =>
            by_cases h : i.val < 147997
            case pos =>
              have hir : i = (147996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147996
            case neg =>
              by_cases h : i.val < 147998
              case pos =>
                have hir : i = (147997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147997
              case neg =>
                have hir : i = (147998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147998
          case neg =>
            by_cases h : i.val < 148000
            case pos =>
              have hir : i = (147999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147999
            case neg =>
              by_cases h : i.val < 148001
              case pos =>
                have hir : i = (148000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148000
              case neg =>
                have hir : i = (148001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148001
      case neg =>
        by_cases h : i.val < 148008
        case pos =>
          by_cases h : i.val < 148005
          case pos =>
            by_cases h : i.val < 148003
            case pos =>
              have hir : i = (148002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148002
            case neg =>
              by_cases h : i.val < 148004
              case pos =>
                have hir : i = (148003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148003
              case neg =>
                have hir : i = (148004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148004
          case neg =>
            by_cases h : i.val < 148006
            case pos =>
              have hir : i = (148005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148005
            case neg =>
              by_cases h : i.val < 148007
              case pos =>
                have hir : i = (148006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148006
              case neg =>
                have hir : i = (148007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148007
        case neg =>
          by_cases h : i.val < 148011
          case pos =>
            by_cases h : i.val < 148009
            case pos =>
              have hir : i = (148008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148008
            case neg =>
              by_cases h : i.val < 148010
              case pos =>
                have hir : i = (148009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148009
              case neg =>
                have hir : i = (148010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148010
          case neg =>
            by_cases h : i.val < 148013
            case pos =>
              by_cases h : i.val < 148012
              case pos =>
                have hir : i = (148011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148011
              case neg =>
                have hir : i = (148012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148012
            case neg =>
              by_cases h : i.val < 148014
              case pos =>
                have hir : i = (148013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148013
              case neg =>
                have hir : i = (148014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148014
    case neg =>
      by_cases h : i.val < 148027
      case pos =>
        by_cases h : i.val < 148021
        case pos =>
          by_cases h : i.val < 148018
          case pos =>
            by_cases h : i.val < 148016
            case pos =>
              have hir : i = (148015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148015
            case neg =>
              by_cases h : i.val < 148017
              case pos =>
                have hir : i = (148016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148016
              case neg =>
                have hir : i = (148017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148017
          case neg =>
            by_cases h : i.val < 148019
            case pos =>
              have hir : i = (148018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148018
            case neg =>
              by_cases h : i.val < 148020
              case pos =>
                have hir : i = (148019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148019
              case neg =>
                have hir : i = (148020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148020
        case neg =>
          by_cases h : i.val < 148024
          case pos =>
            by_cases h : i.val < 148022
            case pos =>
              have hir : i = (148021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148021
            case neg =>
              by_cases h : i.val < 148023
              case pos =>
                have hir : i = (148022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148022
              case neg =>
                have hir : i = (148023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148023
          case neg =>
            by_cases h : i.val < 148025
            case pos =>
              have hir : i = (148024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148024
            case neg =>
              by_cases h : i.val < 148026
              case pos =>
                have hir : i = (148025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148025
              case neg =>
                have hir : i = (148026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148026
      case neg =>
        by_cases h : i.val < 148033
        case pos =>
          by_cases h : i.val < 148030
          case pos =>
            by_cases h : i.val < 148028
            case pos =>
              have hir : i = (148027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148027
            case neg =>
              by_cases h : i.val < 148029
              case pos =>
                have hir : i = (148028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148028
              case neg =>
                have hir : i = (148029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148029
          case neg =>
            by_cases h : i.val < 148031
            case pos =>
              have hir : i = (148030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148030
            case neg =>
              by_cases h : i.val < 148032
              case pos =>
                have hir : i = (148031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148031
              case neg =>
                have hir : i = (148032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148032
        case neg =>
          by_cases h : i.val < 148036
          case pos =>
            by_cases h : i.val < 148034
            case pos =>
              have hir : i = (148033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148033
            case neg =>
              by_cases h : i.val < 148035
              case pos =>
                have hir : i = (148034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148034
              case neg =>
                have hir : i = (148035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148035
          case neg =>
            by_cases h : i.val < 148038
            case pos =>
              by_cases h : i.val < 148037
              case pos =>
                have hir : i = (148036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148036
              case neg =>
                have hir : i = (148037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148037
            case neg =>
              by_cases h : i.val < 148039
              case pos =>
                have hir : i = (148038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148038
              case neg =>
                have hir : i = (148039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I143

/-- The complete scalar relation interval [148040,148140). -/
theorem I144 (i : Fin 149155) (hlo : 148040 ≤ i.val) (hhi : i.val < 148140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 148090
  case pos =>
    by_cases h : i.val < 148065
    case pos =>
      by_cases h : i.val < 148052
      case pos =>
        by_cases h : i.val < 148046
        case pos =>
          by_cases h : i.val < 148043
          case pos =>
            by_cases h : i.val < 148041
            case pos =>
              have hir : i = (148040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148040
            case neg =>
              by_cases h : i.val < 148042
              case pos =>
                have hir : i = (148041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148041
              case neg =>
                have hir : i = (148042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148042
          case neg =>
            by_cases h : i.val < 148044
            case pos =>
              have hir : i = (148043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148043
            case neg =>
              by_cases h : i.val < 148045
              case pos =>
                have hir : i = (148044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148044
              case neg =>
                have hir : i = (148045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148045
        case neg =>
          by_cases h : i.val < 148049
          case pos =>
            by_cases h : i.val < 148047
            case pos =>
              have hir : i = (148046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148046
            case neg =>
              by_cases h : i.val < 148048
              case pos =>
                have hir : i = (148047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148047
              case neg =>
                have hir : i = (148048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148048
          case neg =>
            by_cases h : i.val < 148050
            case pos =>
              have hir : i = (148049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148049
            case neg =>
              by_cases h : i.val < 148051
              case pos =>
                have hir : i = (148050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148050
              case neg =>
                have hir : i = (148051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148051
      case neg =>
        by_cases h : i.val < 148058
        case pos =>
          by_cases h : i.val < 148055
          case pos =>
            by_cases h : i.val < 148053
            case pos =>
              have hir : i = (148052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148052
            case neg =>
              by_cases h : i.val < 148054
              case pos =>
                have hir : i = (148053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148053
              case neg =>
                have hir : i = (148054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148054
          case neg =>
            by_cases h : i.val < 148056
            case pos =>
              have hir : i = (148055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148055
            case neg =>
              by_cases h : i.val < 148057
              case pos =>
                have hir : i = (148056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148056
              case neg =>
                have hir : i = (148057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148057
        case neg =>
          by_cases h : i.val < 148061
          case pos =>
            by_cases h : i.val < 148059
            case pos =>
              have hir : i = (148058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148058
            case neg =>
              by_cases h : i.val < 148060
              case pos =>
                have hir : i = (148059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148059
              case neg =>
                have hir : i = (148060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148060
          case neg =>
            by_cases h : i.val < 148063
            case pos =>
              by_cases h : i.val < 148062
              case pos =>
                have hir : i = (148061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148061
              case neg =>
                have hir : i = (148062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148062
            case neg =>
              by_cases h : i.val < 148064
              case pos =>
                have hir : i = (148063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148063
              case neg =>
                have hir : i = (148064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148064
    case neg =>
      by_cases h : i.val < 148077
      case pos =>
        by_cases h : i.val < 148071
        case pos =>
          by_cases h : i.val < 148068
          case pos =>
            by_cases h : i.val < 148066
            case pos =>
              have hir : i = (148065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148065
            case neg =>
              by_cases h : i.val < 148067
              case pos =>
                have hir : i = (148066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148066
              case neg =>
                have hir : i = (148067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148067
          case neg =>
            by_cases h : i.val < 148069
            case pos =>
              have hir : i = (148068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148068
            case neg =>
              by_cases h : i.val < 148070
              case pos =>
                have hir : i = (148069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148069
              case neg =>
                have hir : i = (148070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148070
        case neg =>
          by_cases h : i.val < 148074
          case pos =>
            by_cases h : i.val < 148072
            case pos =>
              have hir : i = (148071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148071
            case neg =>
              by_cases h : i.val < 148073
              case pos =>
                have hir : i = (148072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148072
              case neg =>
                have hir : i = (148073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148073
          case neg =>
            by_cases h : i.val < 148075
            case pos =>
              have hir : i = (148074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148074
            case neg =>
              by_cases h : i.val < 148076
              case pos =>
                have hir : i = (148075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148075
              case neg =>
                have hir : i = (148076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148076
      case neg =>
        by_cases h : i.val < 148083
        case pos =>
          by_cases h : i.val < 148080
          case pos =>
            by_cases h : i.val < 148078
            case pos =>
              have hir : i = (148077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148077
            case neg =>
              by_cases h : i.val < 148079
              case pos =>
                have hir : i = (148078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148078
              case neg =>
                have hir : i = (148079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148079
          case neg =>
            by_cases h : i.val < 148081
            case pos =>
              have hir : i = (148080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148080
            case neg =>
              by_cases h : i.val < 148082
              case pos =>
                have hir : i = (148081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148081
              case neg =>
                have hir : i = (148082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148082
        case neg =>
          by_cases h : i.val < 148086
          case pos =>
            by_cases h : i.val < 148084
            case pos =>
              have hir : i = (148083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148083
            case neg =>
              by_cases h : i.val < 148085
              case pos =>
                have hir : i = (148084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148084
              case neg =>
                have hir : i = (148085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148085
          case neg =>
            by_cases h : i.val < 148088
            case pos =>
              by_cases h : i.val < 148087
              case pos =>
                have hir : i = (148086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148086
              case neg =>
                have hir : i = (148087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148087
            case neg =>
              by_cases h : i.val < 148089
              case pos =>
                have hir : i = (148088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148088
              case neg =>
                have hir : i = (148089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148089
  case neg =>
    by_cases h : i.val < 148115
    case pos =>
      by_cases h : i.val < 148102
      case pos =>
        by_cases h : i.val < 148096
        case pos =>
          by_cases h : i.val < 148093
          case pos =>
            by_cases h : i.val < 148091
            case pos =>
              have hir : i = (148090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148090
            case neg =>
              by_cases h : i.val < 148092
              case pos =>
                have hir : i = (148091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148091
              case neg =>
                have hir : i = (148092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148092
          case neg =>
            by_cases h : i.val < 148094
            case pos =>
              have hir : i = (148093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148093
            case neg =>
              by_cases h : i.val < 148095
              case pos =>
                have hir : i = (148094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148094
              case neg =>
                have hir : i = (148095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148095
        case neg =>
          by_cases h : i.val < 148099
          case pos =>
            by_cases h : i.val < 148097
            case pos =>
              have hir : i = (148096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148096
            case neg =>
              by_cases h : i.val < 148098
              case pos =>
                have hir : i = (148097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148097
              case neg =>
                have hir : i = (148098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148098
          case neg =>
            by_cases h : i.val < 148100
            case pos =>
              have hir : i = (148099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148099
            case neg =>
              by_cases h : i.val < 148101
              case pos =>
                have hir : i = (148100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148100
              case neg =>
                have hir : i = (148101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148101
      case neg =>
        by_cases h : i.val < 148108
        case pos =>
          by_cases h : i.val < 148105
          case pos =>
            by_cases h : i.val < 148103
            case pos =>
              have hir : i = (148102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148102
            case neg =>
              by_cases h : i.val < 148104
              case pos =>
                have hir : i = (148103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148103
              case neg =>
                have hir : i = (148104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148104
          case neg =>
            by_cases h : i.val < 148106
            case pos =>
              have hir : i = (148105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148105
            case neg =>
              by_cases h : i.val < 148107
              case pos =>
                have hir : i = (148106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148106
              case neg =>
                have hir : i = (148107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148107
        case neg =>
          by_cases h : i.val < 148111
          case pos =>
            by_cases h : i.val < 148109
            case pos =>
              have hir : i = (148108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148108
            case neg =>
              by_cases h : i.val < 148110
              case pos =>
                have hir : i = (148109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148109
              case neg =>
                have hir : i = (148110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148110
          case neg =>
            by_cases h : i.val < 148113
            case pos =>
              by_cases h : i.val < 148112
              case pos =>
                have hir : i = (148111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148111
              case neg =>
                have hir : i = (148112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148112
            case neg =>
              by_cases h : i.val < 148114
              case pos =>
                have hir : i = (148113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148113
              case neg =>
                have hir : i = (148114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148114
    case neg =>
      by_cases h : i.val < 148127
      case pos =>
        by_cases h : i.val < 148121
        case pos =>
          by_cases h : i.val < 148118
          case pos =>
            by_cases h : i.val < 148116
            case pos =>
              have hir : i = (148115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148115
            case neg =>
              by_cases h : i.val < 148117
              case pos =>
                have hir : i = (148116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148116
              case neg =>
                have hir : i = (148117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148117
          case neg =>
            by_cases h : i.val < 148119
            case pos =>
              have hir : i = (148118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148118
            case neg =>
              by_cases h : i.val < 148120
              case pos =>
                have hir : i = (148119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148119
              case neg =>
                have hir : i = (148120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148120
        case neg =>
          by_cases h : i.val < 148124
          case pos =>
            by_cases h : i.val < 148122
            case pos =>
              have hir : i = (148121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148121
            case neg =>
              by_cases h : i.val < 148123
              case pos =>
                have hir : i = (148122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148122
              case neg =>
                have hir : i = (148123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148123
          case neg =>
            by_cases h : i.val < 148125
            case pos =>
              have hir : i = (148124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148124
            case neg =>
              by_cases h : i.val < 148126
              case pos =>
                have hir : i = (148125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148125
              case neg =>
                have hir : i = (148126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148126
      case neg =>
        by_cases h : i.val < 148133
        case pos =>
          by_cases h : i.val < 148130
          case pos =>
            by_cases h : i.val < 148128
            case pos =>
              have hir : i = (148127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148127
            case neg =>
              by_cases h : i.val < 148129
              case pos =>
                have hir : i = (148128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148128
              case neg =>
                have hir : i = (148129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148129
          case neg =>
            by_cases h : i.val < 148131
            case pos =>
              have hir : i = (148130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148130
            case neg =>
              by_cases h : i.val < 148132
              case pos =>
                have hir : i = (148131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148131
              case neg =>
                have hir : i = (148132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148132
        case neg =>
          by_cases h : i.val < 148136
          case pos =>
            by_cases h : i.val < 148134
            case pos =>
              have hir : i = (148133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148133
            case neg =>
              by_cases h : i.val < 148135
              case pos =>
                have hir : i = (148134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148134
              case neg =>
                have hir : i = (148135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148135
          case neg =>
            by_cases h : i.val < 148138
            case pos =>
              by_cases h : i.val < 148137
              case pos =>
                have hir : i = (148136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148136
              case neg =>
                have hir : i = (148137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148137
            case neg =>
              by_cases h : i.val < 148139
              case pos =>
                have hir : i = (148138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148138
              case neg =>
                have hir : i = (148139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I144

/-- The complete scalar relation interval [148140,148240). -/
theorem I145 (i : Fin 149155) (hlo : 148140 ≤ i.val) (hhi : i.val < 148240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 148190
  case pos =>
    by_cases h : i.val < 148165
    case pos =>
      by_cases h : i.val < 148152
      case pos =>
        by_cases h : i.val < 148146
        case pos =>
          by_cases h : i.val < 148143
          case pos =>
            by_cases h : i.val < 148141
            case pos =>
              have hir : i = (148140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148140
            case neg =>
              by_cases h : i.val < 148142
              case pos =>
                have hir : i = (148141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148141
              case neg =>
                have hir : i = (148142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148142
          case neg =>
            by_cases h : i.val < 148144
            case pos =>
              have hir : i = (148143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148143
            case neg =>
              by_cases h : i.val < 148145
              case pos =>
                have hir : i = (148144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148144
              case neg =>
                have hir : i = (148145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148145
        case neg =>
          by_cases h : i.val < 148149
          case pos =>
            by_cases h : i.val < 148147
            case pos =>
              have hir : i = (148146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148146
            case neg =>
              by_cases h : i.val < 148148
              case pos =>
                have hir : i = (148147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148147
              case neg =>
                have hir : i = (148148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148148
          case neg =>
            by_cases h : i.val < 148150
            case pos =>
              have hir : i = (148149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148149
            case neg =>
              by_cases h : i.val < 148151
              case pos =>
                have hir : i = (148150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148150
              case neg =>
                have hir : i = (148151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148151
      case neg =>
        by_cases h : i.val < 148158
        case pos =>
          by_cases h : i.val < 148155
          case pos =>
            by_cases h : i.val < 148153
            case pos =>
              have hir : i = (148152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148152
            case neg =>
              by_cases h : i.val < 148154
              case pos =>
                have hir : i = (148153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148153
              case neg =>
                have hir : i = (148154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148154
          case neg =>
            by_cases h : i.val < 148156
            case pos =>
              have hir : i = (148155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148155
            case neg =>
              by_cases h : i.val < 148157
              case pos =>
                have hir : i = (148156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148156
              case neg =>
                have hir : i = (148157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148157
        case neg =>
          by_cases h : i.val < 148161
          case pos =>
            by_cases h : i.val < 148159
            case pos =>
              have hir : i = (148158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148158
            case neg =>
              by_cases h : i.val < 148160
              case pos =>
                have hir : i = (148159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148159
              case neg =>
                have hir : i = (148160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148160
          case neg =>
            by_cases h : i.val < 148163
            case pos =>
              by_cases h : i.val < 148162
              case pos =>
                have hir : i = (148161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148161
              case neg =>
                have hir : i = (148162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148162
            case neg =>
              by_cases h : i.val < 148164
              case pos =>
                have hir : i = (148163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148163
              case neg =>
                have hir : i = (148164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148164
    case neg =>
      by_cases h : i.val < 148177
      case pos =>
        by_cases h : i.val < 148171
        case pos =>
          by_cases h : i.val < 148168
          case pos =>
            by_cases h : i.val < 148166
            case pos =>
              have hir : i = (148165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148165
            case neg =>
              by_cases h : i.val < 148167
              case pos =>
                have hir : i = (148166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148166
              case neg =>
                have hir : i = (148167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148167
          case neg =>
            by_cases h : i.val < 148169
            case pos =>
              have hir : i = (148168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148168
            case neg =>
              by_cases h : i.val < 148170
              case pos =>
                have hir : i = (148169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148169
              case neg =>
                have hir : i = (148170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148170
        case neg =>
          by_cases h : i.val < 148174
          case pos =>
            by_cases h : i.val < 148172
            case pos =>
              have hir : i = (148171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148171
            case neg =>
              by_cases h : i.val < 148173
              case pos =>
                have hir : i = (148172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148172
              case neg =>
                have hir : i = (148173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148173
          case neg =>
            by_cases h : i.val < 148175
            case pos =>
              have hir : i = (148174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148174
            case neg =>
              by_cases h : i.val < 148176
              case pos =>
                have hir : i = (148175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148175
              case neg =>
                have hir : i = (148176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148176
      case neg =>
        by_cases h : i.val < 148183
        case pos =>
          by_cases h : i.val < 148180
          case pos =>
            by_cases h : i.val < 148178
            case pos =>
              have hir : i = (148177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148177
            case neg =>
              by_cases h : i.val < 148179
              case pos =>
                have hir : i = (148178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148178
              case neg =>
                have hir : i = (148179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148179
          case neg =>
            by_cases h : i.val < 148181
            case pos =>
              have hir : i = (148180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148180
            case neg =>
              by_cases h : i.val < 148182
              case pos =>
                have hir : i = (148181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148181
              case neg =>
                have hir : i = (148182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148182
        case neg =>
          by_cases h : i.val < 148186
          case pos =>
            by_cases h : i.val < 148184
            case pos =>
              have hir : i = (148183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148183
            case neg =>
              by_cases h : i.val < 148185
              case pos =>
                have hir : i = (148184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148184
              case neg =>
                have hir : i = (148185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148185
          case neg =>
            by_cases h : i.val < 148188
            case pos =>
              by_cases h : i.val < 148187
              case pos =>
                have hir : i = (148186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148186
              case neg =>
                have hir : i = (148187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148187
            case neg =>
              by_cases h : i.val < 148189
              case pos =>
                have hir : i = (148188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148188
              case neg =>
                have hir : i = (148189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148189
  case neg =>
    by_cases h : i.val < 148215
    case pos =>
      by_cases h : i.val < 148202
      case pos =>
        by_cases h : i.val < 148196
        case pos =>
          by_cases h : i.val < 148193
          case pos =>
            by_cases h : i.val < 148191
            case pos =>
              have hir : i = (148190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148190
            case neg =>
              by_cases h : i.val < 148192
              case pos =>
                have hir : i = (148191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148191
              case neg =>
                have hir : i = (148192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148192
          case neg =>
            by_cases h : i.val < 148194
            case pos =>
              have hir : i = (148193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148193
            case neg =>
              by_cases h : i.val < 148195
              case pos =>
                have hir : i = (148194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148194
              case neg =>
                have hir : i = (148195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148195
        case neg =>
          by_cases h : i.val < 148199
          case pos =>
            by_cases h : i.val < 148197
            case pos =>
              have hir : i = (148196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148196
            case neg =>
              by_cases h : i.val < 148198
              case pos =>
                have hir : i = (148197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148197
              case neg =>
                have hir : i = (148198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148198
          case neg =>
            by_cases h : i.val < 148200
            case pos =>
              have hir : i = (148199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148199
            case neg =>
              by_cases h : i.val < 148201
              case pos =>
                have hir : i = (148200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148200
              case neg =>
                have hir : i = (148201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148201
      case neg =>
        by_cases h : i.val < 148208
        case pos =>
          by_cases h : i.val < 148205
          case pos =>
            by_cases h : i.val < 148203
            case pos =>
              have hir : i = (148202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148202
            case neg =>
              by_cases h : i.val < 148204
              case pos =>
                have hir : i = (148203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148203
              case neg =>
                have hir : i = (148204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148204
          case neg =>
            by_cases h : i.val < 148206
            case pos =>
              have hir : i = (148205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148205
            case neg =>
              by_cases h : i.val < 148207
              case pos =>
                have hir : i = (148206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148206
              case neg =>
                have hir : i = (148207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148207
        case neg =>
          by_cases h : i.val < 148211
          case pos =>
            by_cases h : i.val < 148209
            case pos =>
              have hir : i = (148208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148208
            case neg =>
              by_cases h : i.val < 148210
              case pos =>
                have hir : i = (148209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148209
              case neg =>
                have hir : i = (148210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148210
          case neg =>
            by_cases h : i.val < 148213
            case pos =>
              by_cases h : i.val < 148212
              case pos =>
                have hir : i = (148211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148211
              case neg =>
                have hir : i = (148212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148212
            case neg =>
              by_cases h : i.val < 148214
              case pos =>
                have hir : i = (148213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148213
              case neg =>
                have hir : i = (148214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148214
    case neg =>
      by_cases h : i.val < 148227
      case pos =>
        by_cases h : i.val < 148221
        case pos =>
          by_cases h : i.val < 148218
          case pos =>
            by_cases h : i.val < 148216
            case pos =>
              have hir : i = (148215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148215
            case neg =>
              by_cases h : i.val < 148217
              case pos =>
                have hir : i = (148216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148216
              case neg =>
                have hir : i = (148217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148217
          case neg =>
            by_cases h : i.val < 148219
            case pos =>
              have hir : i = (148218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148218
            case neg =>
              by_cases h : i.val < 148220
              case pos =>
                have hir : i = (148219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148219
              case neg =>
                have hir : i = (148220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148220
        case neg =>
          by_cases h : i.val < 148224
          case pos =>
            by_cases h : i.val < 148222
            case pos =>
              have hir : i = (148221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148221
            case neg =>
              by_cases h : i.val < 148223
              case pos =>
                have hir : i = (148222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148222
              case neg =>
                have hir : i = (148223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148223
          case neg =>
            by_cases h : i.val < 148225
            case pos =>
              have hir : i = (148224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148224
            case neg =>
              by_cases h : i.val < 148226
              case pos =>
                have hir : i = (148225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148225
              case neg =>
                have hir : i = (148226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148226
      case neg =>
        by_cases h : i.val < 148233
        case pos =>
          by_cases h : i.val < 148230
          case pos =>
            by_cases h : i.val < 148228
            case pos =>
              have hir : i = (148227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148227
            case neg =>
              by_cases h : i.val < 148229
              case pos =>
                have hir : i = (148228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148228
              case neg =>
                have hir : i = (148229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148229
          case neg =>
            by_cases h : i.val < 148231
            case pos =>
              have hir : i = (148230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148230
            case neg =>
              by_cases h : i.val < 148232
              case pos =>
                have hir : i = (148231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148231
              case neg =>
                have hir : i = (148232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148232
        case neg =>
          by_cases h : i.val < 148236
          case pos =>
            by_cases h : i.val < 148234
            case pos =>
              have hir : i = (148233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148233
            case neg =>
              by_cases h : i.val < 148235
              case pos =>
                have hir : i = (148234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148234
              case neg =>
                have hir : i = (148235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148235
          case neg =>
            by_cases h : i.val < 148238
            case pos =>
              by_cases h : i.val < 148237
              case pos =>
                have hir : i = (148236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148236
              case neg =>
                have hir : i = (148237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148237
            case neg =>
              by_cases h : i.val < 148239
              case pos =>
                have hir : i = (148238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148238
              case neg =>
                have hir : i = (148239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I145

/-- The complete scalar relation interval [148240,148340). -/
theorem I146 (i : Fin 149155) (hlo : 148240 ≤ i.val) (hhi : i.val < 148340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 148290
  case pos =>
    by_cases h : i.val < 148265
    case pos =>
      by_cases h : i.val < 148252
      case pos =>
        by_cases h : i.val < 148246
        case pos =>
          by_cases h : i.val < 148243
          case pos =>
            by_cases h : i.val < 148241
            case pos =>
              have hir : i = (148240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148240
            case neg =>
              by_cases h : i.val < 148242
              case pos =>
                have hir : i = (148241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148241
              case neg =>
                have hir : i = (148242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148242
          case neg =>
            by_cases h : i.val < 148244
            case pos =>
              have hir : i = (148243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148243
            case neg =>
              by_cases h : i.val < 148245
              case pos =>
                have hir : i = (148244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148244
              case neg =>
                have hir : i = (148245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148245
        case neg =>
          by_cases h : i.val < 148249
          case pos =>
            by_cases h : i.val < 148247
            case pos =>
              have hir : i = (148246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148246
            case neg =>
              by_cases h : i.val < 148248
              case pos =>
                have hir : i = (148247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148247
              case neg =>
                have hir : i = (148248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148248
          case neg =>
            by_cases h : i.val < 148250
            case pos =>
              have hir : i = (148249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148249
            case neg =>
              by_cases h : i.val < 148251
              case pos =>
                have hir : i = (148250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148250
              case neg =>
                have hir : i = (148251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148251
      case neg =>
        by_cases h : i.val < 148258
        case pos =>
          by_cases h : i.val < 148255
          case pos =>
            by_cases h : i.val < 148253
            case pos =>
              have hir : i = (148252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148252
            case neg =>
              by_cases h : i.val < 148254
              case pos =>
                have hir : i = (148253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148253
              case neg =>
                have hir : i = (148254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148254
          case neg =>
            by_cases h : i.val < 148256
            case pos =>
              have hir : i = (148255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148255
            case neg =>
              by_cases h : i.val < 148257
              case pos =>
                have hir : i = (148256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148256
              case neg =>
                have hir : i = (148257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148257
        case neg =>
          by_cases h : i.val < 148261
          case pos =>
            by_cases h : i.val < 148259
            case pos =>
              have hir : i = (148258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148258
            case neg =>
              by_cases h : i.val < 148260
              case pos =>
                have hir : i = (148259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148259
              case neg =>
                have hir : i = (148260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148260
          case neg =>
            by_cases h : i.val < 148263
            case pos =>
              by_cases h : i.val < 148262
              case pos =>
                have hir : i = (148261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148261
              case neg =>
                have hir : i = (148262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148262
            case neg =>
              by_cases h : i.val < 148264
              case pos =>
                have hir : i = (148263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148263
              case neg =>
                have hir : i = (148264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148264
    case neg =>
      by_cases h : i.val < 148277
      case pos =>
        by_cases h : i.val < 148271
        case pos =>
          by_cases h : i.val < 148268
          case pos =>
            by_cases h : i.val < 148266
            case pos =>
              have hir : i = (148265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148265
            case neg =>
              by_cases h : i.val < 148267
              case pos =>
                have hir : i = (148266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148266
              case neg =>
                have hir : i = (148267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148267
          case neg =>
            by_cases h : i.val < 148269
            case pos =>
              have hir : i = (148268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148268
            case neg =>
              by_cases h : i.val < 148270
              case pos =>
                have hir : i = (148269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148269
              case neg =>
                have hir : i = (148270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148270
        case neg =>
          by_cases h : i.val < 148274
          case pos =>
            by_cases h : i.val < 148272
            case pos =>
              have hir : i = (148271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148271
            case neg =>
              by_cases h : i.val < 148273
              case pos =>
                have hir : i = (148272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148272
              case neg =>
                have hir : i = (148273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148273
          case neg =>
            by_cases h : i.val < 148275
            case pos =>
              have hir : i = (148274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148274
            case neg =>
              by_cases h : i.val < 148276
              case pos =>
                have hir : i = (148275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148275
              case neg =>
                have hir : i = (148276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148276
      case neg =>
        by_cases h : i.val < 148283
        case pos =>
          by_cases h : i.val < 148280
          case pos =>
            by_cases h : i.val < 148278
            case pos =>
              have hir : i = (148277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148277
            case neg =>
              by_cases h : i.val < 148279
              case pos =>
                have hir : i = (148278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148278
              case neg =>
                have hir : i = (148279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148279
          case neg =>
            by_cases h : i.val < 148281
            case pos =>
              have hir : i = (148280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148280
            case neg =>
              by_cases h : i.val < 148282
              case pos =>
                have hir : i = (148281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148281
              case neg =>
                have hir : i = (148282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148282
        case neg =>
          by_cases h : i.val < 148286
          case pos =>
            by_cases h : i.val < 148284
            case pos =>
              have hir : i = (148283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148283
            case neg =>
              by_cases h : i.val < 148285
              case pos =>
                have hir : i = (148284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148284
              case neg =>
                have hir : i = (148285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148285
          case neg =>
            by_cases h : i.val < 148288
            case pos =>
              by_cases h : i.val < 148287
              case pos =>
                have hir : i = (148286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148286
              case neg =>
                have hir : i = (148287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148287
            case neg =>
              by_cases h : i.val < 148289
              case pos =>
                have hir : i = (148288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148288
              case neg =>
                have hir : i = (148289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148289
  case neg =>
    by_cases h : i.val < 148315
    case pos =>
      by_cases h : i.val < 148302
      case pos =>
        by_cases h : i.val < 148296
        case pos =>
          by_cases h : i.val < 148293
          case pos =>
            by_cases h : i.val < 148291
            case pos =>
              have hir : i = (148290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148290
            case neg =>
              by_cases h : i.val < 148292
              case pos =>
                have hir : i = (148291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148291
              case neg =>
                have hir : i = (148292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148292
          case neg =>
            by_cases h : i.val < 148294
            case pos =>
              have hir : i = (148293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148293
            case neg =>
              by_cases h : i.val < 148295
              case pos =>
                have hir : i = (148294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148294
              case neg =>
                have hir : i = (148295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148295
        case neg =>
          by_cases h : i.val < 148299
          case pos =>
            by_cases h : i.val < 148297
            case pos =>
              have hir : i = (148296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148296
            case neg =>
              by_cases h : i.val < 148298
              case pos =>
                have hir : i = (148297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148297
              case neg =>
                have hir : i = (148298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148298
          case neg =>
            by_cases h : i.val < 148300
            case pos =>
              have hir : i = (148299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148299
            case neg =>
              by_cases h : i.val < 148301
              case pos =>
                have hir : i = (148300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148300
              case neg =>
                have hir : i = (148301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148301
      case neg =>
        by_cases h : i.val < 148308
        case pos =>
          by_cases h : i.val < 148305
          case pos =>
            by_cases h : i.val < 148303
            case pos =>
              have hir : i = (148302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148302
            case neg =>
              by_cases h : i.val < 148304
              case pos =>
                have hir : i = (148303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148303
              case neg =>
                have hir : i = (148304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148304
          case neg =>
            by_cases h : i.val < 148306
            case pos =>
              have hir : i = (148305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148305
            case neg =>
              by_cases h : i.val < 148307
              case pos =>
                have hir : i = (148306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148306
              case neg =>
                have hir : i = (148307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148307
        case neg =>
          by_cases h : i.val < 148311
          case pos =>
            by_cases h : i.val < 148309
            case pos =>
              have hir : i = (148308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148308
            case neg =>
              by_cases h : i.val < 148310
              case pos =>
                have hir : i = (148309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148309
              case neg =>
                have hir : i = (148310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148310
          case neg =>
            by_cases h : i.val < 148313
            case pos =>
              by_cases h : i.val < 148312
              case pos =>
                have hir : i = (148311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148311
              case neg =>
                have hir : i = (148312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148312
            case neg =>
              by_cases h : i.val < 148314
              case pos =>
                have hir : i = (148313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148313
              case neg =>
                have hir : i = (148314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148314
    case neg =>
      by_cases h : i.val < 148327
      case pos =>
        by_cases h : i.val < 148321
        case pos =>
          by_cases h : i.val < 148318
          case pos =>
            by_cases h : i.val < 148316
            case pos =>
              have hir : i = (148315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148315
            case neg =>
              by_cases h : i.val < 148317
              case pos =>
                have hir : i = (148316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148316
              case neg =>
                have hir : i = (148317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148317
          case neg =>
            by_cases h : i.val < 148319
            case pos =>
              have hir : i = (148318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148318
            case neg =>
              by_cases h : i.val < 148320
              case pos =>
                have hir : i = (148319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148319
              case neg =>
                have hir : i = (148320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148320
        case neg =>
          by_cases h : i.val < 148324
          case pos =>
            by_cases h : i.val < 148322
            case pos =>
              have hir : i = (148321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148321
            case neg =>
              by_cases h : i.val < 148323
              case pos =>
                have hir : i = (148322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148322
              case neg =>
                have hir : i = (148323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148323
          case neg =>
            by_cases h : i.val < 148325
            case pos =>
              have hir : i = (148324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148324
            case neg =>
              by_cases h : i.val < 148326
              case pos =>
                have hir : i = (148325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148325
              case neg =>
                have hir : i = (148326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148326
      case neg =>
        by_cases h : i.val < 148333
        case pos =>
          by_cases h : i.val < 148330
          case pos =>
            by_cases h : i.val < 148328
            case pos =>
              have hir : i = (148327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148327
            case neg =>
              by_cases h : i.val < 148329
              case pos =>
                have hir : i = (148328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148328
              case neg =>
                have hir : i = (148329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148329
          case neg =>
            by_cases h : i.val < 148331
            case pos =>
              have hir : i = (148330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148330
            case neg =>
              by_cases h : i.val < 148332
              case pos =>
                have hir : i = (148331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148331
              case neg =>
                have hir : i = (148332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148332
        case neg =>
          by_cases h : i.val < 148336
          case pos =>
            by_cases h : i.val < 148334
            case pos =>
              have hir : i = (148333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148333
            case neg =>
              by_cases h : i.val < 148335
              case pos =>
                have hir : i = (148334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148334
              case neg =>
                have hir : i = (148335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148335
          case neg =>
            by_cases h : i.val < 148338
            case pos =>
              by_cases h : i.val < 148337
              case pos =>
                have hir : i = (148336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148336
              case neg =>
                have hir : i = (148337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148337
            case neg =>
              by_cases h : i.val < 148339
              case pos =>
                have hir : i = (148338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148338
              case neg =>
                have hir : i = (148339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I146

/-- The complete scalar relation interval [148340,148440). -/
theorem I147 (i : Fin 149155) (hlo : 148340 ≤ i.val) (hhi : i.val < 148440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 148390
  case pos =>
    by_cases h : i.val < 148365
    case pos =>
      by_cases h : i.val < 148352
      case pos =>
        by_cases h : i.val < 148346
        case pos =>
          by_cases h : i.val < 148343
          case pos =>
            by_cases h : i.val < 148341
            case pos =>
              have hir : i = (148340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148340
            case neg =>
              by_cases h : i.val < 148342
              case pos =>
                have hir : i = (148341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148341
              case neg =>
                have hir : i = (148342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148342
          case neg =>
            by_cases h : i.val < 148344
            case pos =>
              have hir : i = (148343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148343
            case neg =>
              by_cases h : i.val < 148345
              case pos =>
                have hir : i = (148344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148344
              case neg =>
                have hir : i = (148345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148345
        case neg =>
          by_cases h : i.val < 148349
          case pos =>
            by_cases h : i.val < 148347
            case pos =>
              have hir : i = (148346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148346
            case neg =>
              by_cases h : i.val < 148348
              case pos =>
                have hir : i = (148347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148347
              case neg =>
                have hir : i = (148348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148348
          case neg =>
            by_cases h : i.val < 148350
            case pos =>
              have hir : i = (148349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148349
            case neg =>
              by_cases h : i.val < 148351
              case pos =>
                have hir : i = (148350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148350
              case neg =>
                have hir : i = (148351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148351
      case neg =>
        by_cases h : i.val < 148358
        case pos =>
          by_cases h : i.val < 148355
          case pos =>
            by_cases h : i.val < 148353
            case pos =>
              have hir : i = (148352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148352
            case neg =>
              by_cases h : i.val < 148354
              case pos =>
                have hir : i = (148353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148353
              case neg =>
                have hir : i = (148354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148354
          case neg =>
            by_cases h : i.val < 148356
            case pos =>
              have hir : i = (148355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148355
            case neg =>
              by_cases h : i.val < 148357
              case pos =>
                have hir : i = (148356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148356
              case neg =>
                have hir : i = (148357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148357
        case neg =>
          by_cases h : i.val < 148361
          case pos =>
            by_cases h : i.val < 148359
            case pos =>
              have hir : i = (148358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148358
            case neg =>
              by_cases h : i.val < 148360
              case pos =>
                have hir : i = (148359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148359
              case neg =>
                have hir : i = (148360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148360
          case neg =>
            by_cases h : i.val < 148363
            case pos =>
              by_cases h : i.val < 148362
              case pos =>
                have hir : i = (148361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148361
              case neg =>
                have hir : i = (148362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148362
            case neg =>
              by_cases h : i.val < 148364
              case pos =>
                have hir : i = (148363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148363
              case neg =>
                have hir : i = (148364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148364
    case neg =>
      by_cases h : i.val < 148377
      case pos =>
        by_cases h : i.val < 148371
        case pos =>
          by_cases h : i.val < 148368
          case pos =>
            by_cases h : i.val < 148366
            case pos =>
              have hir : i = (148365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148365
            case neg =>
              by_cases h : i.val < 148367
              case pos =>
                have hir : i = (148366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148366
              case neg =>
                have hir : i = (148367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148367
          case neg =>
            by_cases h : i.val < 148369
            case pos =>
              have hir : i = (148368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148368
            case neg =>
              by_cases h : i.val < 148370
              case pos =>
                have hir : i = (148369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148369
              case neg =>
                have hir : i = (148370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148370
        case neg =>
          by_cases h : i.val < 148374
          case pos =>
            by_cases h : i.val < 148372
            case pos =>
              have hir : i = (148371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148371
            case neg =>
              by_cases h : i.val < 148373
              case pos =>
                have hir : i = (148372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148372
              case neg =>
                have hir : i = (148373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148373
          case neg =>
            by_cases h : i.val < 148375
            case pos =>
              have hir : i = (148374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148374
            case neg =>
              by_cases h : i.val < 148376
              case pos =>
                have hir : i = (148375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148375
              case neg =>
                have hir : i = (148376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148376
      case neg =>
        by_cases h : i.val < 148383
        case pos =>
          by_cases h : i.val < 148380
          case pos =>
            by_cases h : i.val < 148378
            case pos =>
              have hir : i = (148377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148377
            case neg =>
              by_cases h : i.val < 148379
              case pos =>
                have hir : i = (148378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148378
              case neg =>
                have hir : i = (148379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148379
          case neg =>
            by_cases h : i.val < 148381
            case pos =>
              have hir : i = (148380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148380
            case neg =>
              by_cases h : i.val < 148382
              case pos =>
                have hir : i = (148381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148381
              case neg =>
                have hir : i = (148382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148382
        case neg =>
          by_cases h : i.val < 148386
          case pos =>
            by_cases h : i.val < 148384
            case pos =>
              have hir : i = (148383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148383
            case neg =>
              by_cases h : i.val < 148385
              case pos =>
                have hir : i = (148384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148384
              case neg =>
                have hir : i = (148385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148385
          case neg =>
            by_cases h : i.val < 148388
            case pos =>
              by_cases h : i.val < 148387
              case pos =>
                have hir : i = (148386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148386
              case neg =>
                have hir : i = (148387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148387
            case neg =>
              by_cases h : i.val < 148389
              case pos =>
                have hir : i = (148388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148388
              case neg =>
                have hir : i = (148389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148389
  case neg =>
    by_cases h : i.val < 148415
    case pos =>
      by_cases h : i.val < 148402
      case pos =>
        by_cases h : i.val < 148396
        case pos =>
          by_cases h : i.val < 148393
          case pos =>
            by_cases h : i.val < 148391
            case pos =>
              have hir : i = (148390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148390
            case neg =>
              by_cases h : i.val < 148392
              case pos =>
                have hir : i = (148391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148391
              case neg =>
                have hir : i = (148392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148392
          case neg =>
            by_cases h : i.val < 148394
            case pos =>
              have hir : i = (148393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148393
            case neg =>
              by_cases h : i.val < 148395
              case pos =>
                have hir : i = (148394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148394
              case neg =>
                have hir : i = (148395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148395
        case neg =>
          by_cases h : i.val < 148399
          case pos =>
            by_cases h : i.val < 148397
            case pos =>
              have hir : i = (148396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148396
            case neg =>
              by_cases h : i.val < 148398
              case pos =>
                have hir : i = (148397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148397
              case neg =>
                have hir : i = (148398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148398
          case neg =>
            by_cases h : i.val < 148400
            case pos =>
              have hir : i = (148399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148399
            case neg =>
              by_cases h : i.val < 148401
              case pos =>
                have hir : i = (148400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148400
              case neg =>
                have hir : i = (148401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148401
      case neg =>
        by_cases h : i.val < 148408
        case pos =>
          by_cases h : i.val < 148405
          case pos =>
            by_cases h : i.val < 148403
            case pos =>
              have hir : i = (148402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148402
            case neg =>
              by_cases h : i.val < 148404
              case pos =>
                have hir : i = (148403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148403
              case neg =>
                have hir : i = (148404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148404
          case neg =>
            by_cases h : i.val < 148406
            case pos =>
              have hir : i = (148405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148405
            case neg =>
              by_cases h : i.val < 148407
              case pos =>
                have hir : i = (148406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148406
              case neg =>
                have hir : i = (148407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148407
        case neg =>
          by_cases h : i.val < 148411
          case pos =>
            by_cases h : i.val < 148409
            case pos =>
              have hir : i = (148408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148408
            case neg =>
              by_cases h : i.val < 148410
              case pos =>
                have hir : i = (148409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148409
              case neg =>
                have hir : i = (148410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148410
          case neg =>
            by_cases h : i.val < 148413
            case pos =>
              by_cases h : i.val < 148412
              case pos =>
                have hir : i = (148411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148411
              case neg =>
                have hir : i = (148412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148412
            case neg =>
              by_cases h : i.val < 148414
              case pos =>
                have hir : i = (148413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148413
              case neg =>
                have hir : i = (148414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148414
    case neg =>
      by_cases h : i.val < 148427
      case pos =>
        by_cases h : i.val < 148421
        case pos =>
          by_cases h : i.val < 148418
          case pos =>
            by_cases h : i.val < 148416
            case pos =>
              have hir : i = (148415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148415
            case neg =>
              by_cases h : i.val < 148417
              case pos =>
                have hir : i = (148416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148416
              case neg =>
                have hir : i = (148417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148417
          case neg =>
            by_cases h : i.val < 148419
            case pos =>
              have hir : i = (148418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148418
            case neg =>
              by_cases h : i.val < 148420
              case pos =>
                have hir : i = (148419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148419
              case neg =>
                have hir : i = (148420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148420
        case neg =>
          by_cases h : i.val < 148424
          case pos =>
            by_cases h : i.val < 148422
            case pos =>
              have hir : i = (148421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148421
            case neg =>
              by_cases h : i.val < 148423
              case pos =>
                have hir : i = (148422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148422
              case neg =>
                have hir : i = (148423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148423
          case neg =>
            by_cases h : i.val < 148425
            case pos =>
              have hir : i = (148424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148424
            case neg =>
              by_cases h : i.val < 148426
              case pos =>
                have hir : i = (148425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148425
              case neg =>
                have hir : i = (148426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148426
      case neg =>
        by_cases h : i.val < 148433
        case pos =>
          by_cases h : i.val < 148430
          case pos =>
            by_cases h : i.val < 148428
            case pos =>
              have hir : i = (148427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148427
            case neg =>
              by_cases h : i.val < 148429
              case pos =>
                have hir : i = (148428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148428
              case neg =>
                have hir : i = (148429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148429
          case neg =>
            by_cases h : i.val < 148431
            case pos =>
              have hir : i = (148430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148430
            case neg =>
              by_cases h : i.val < 148432
              case pos =>
                have hir : i = (148431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148431
              case neg =>
                have hir : i = (148432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148432
        case neg =>
          by_cases h : i.val < 148436
          case pos =>
            by_cases h : i.val < 148434
            case pos =>
              have hir : i = (148433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148433
            case neg =>
              by_cases h : i.val < 148435
              case pos =>
                have hir : i = (148434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148434
              case neg =>
                have hir : i = (148435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148435
          case neg =>
            by_cases h : i.val < 148438
            case pos =>
              by_cases h : i.val < 148437
              case pos =>
                have hir : i = (148436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148436
              case neg =>
                have hir : i = (148437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148437
            case neg =>
              by_cases h : i.val < 148439
              case pos =>
                have hir : i = (148438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148438
              case neg =>
                have hir : i = (148439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I147

/-- The complete scalar relation interval [148440,148540). -/
theorem I148 (i : Fin 149155) (hlo : 148440 ≤ i.val) (hhi : i.val < 148540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 148490
  case pos =>
    by_cases h : i.val < 148465
    case pos =>
      by_cases h : i.val < 148452
      case pos =>
        by_cases h : i.val < 148446
        case pos =>
          by_cases h : i.val < 148443
          case pos =>
            by_cases h : i.val < 148441
            case pos =>
              have hir : i = (148440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148440
            case neg =>
              by_cases h : i.val < 148442
              case pos =>
                have hir : i = (148441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148441
              case neg =>
                have hir : i = (148442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148442
          case neg =>
            by_cases h : i.val < 148444
            case pos =>
              have hir : i = (148443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148443
            case neg =>
              by_cases h : i.val < 148445
              case pos =>
                have hir : i = (148444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148444
              case neg =>
                have hir : i = (148445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148445
        case neg =>
          by_cases h : i.val < 148449
          case pos =>
            by_cases h : i.val < 148447
            case pos =>
              have hir : i = (148446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148446
            case neg =>
              by_cases h : i.val < 148448
              case pos =>
                have hir : i = (148447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148447
              case neg =>
                have hir : i = (148448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148448
          case neg =>
            by_cases h : i.val < 148450
            case pos =>
              have hir : i = (148449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148449
            case neg =>
              by_cases h : i.val < 148451
              case pos =>
                have hir : i = (148450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148450
              case neg =>
                have hir : i = (148451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148451
      case neg =>
        by_cases h : i.val < 148458
        case pos =>
          by_cases h : i.val < 148455
          case pos =>
            by_cases h : i.val < 148453
            case pos =>
              have hir : i = (148452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148452
            case neg =>
              by_cases h : i.val < 148454
              case pos =>
                have hir : i = (148453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148453
              case neg =>
                have hir : i = (148454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148454
          case neg =>
            by_cases h : i.val < 148456
            case pos =>
              have hir : i = (148455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148455
            case neg =>
              by_cases h : i.val < 148457
              case pos =>
                have hir : i = (148456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148456
              case neg =>
                have hir : i = (148457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148457
        case neg =>
          by_cases h : i.val < 148461
          case pos =>
            by_cases h : i.val < 148459
            case pos =>
              have hir : i = (148458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148458
            case neg =>
              by_cases h : i.val < 148460
              case pos =>
                have hir : i = (148459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148459
              case neg =>
                have hir : i = (148460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148460
          case neg =>
            by_cases h : i.val < 148463
            case pos =>
              by_cases h : i.val < 148462
              case pos =>
                have hir : i = (148461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148461
              case neg =>
                have hir : i = (148462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148462
            case neg =>
              by_cases h : i.val < 148464
              case pos =>
                have hir : i = (148463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148463
              case neg =>
                have hir : i = (148464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148464
    case neg =>
      by_cases h : i.val < 148477
      case pos =>
        by_cases h : i.val < 148471
        case pos =>
          by_cases h : i.val < 148468
          case pos =>
            by_cases h : i.val < 148466
            case pos =>
              have hir : i = (148465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148465
            case neg =>
              by_cases h : i.val < 148467
              case pos =>
                have hir : i = (148466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148466
              case neg =>
                have hir : i = (148467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148467
          case neg =>
            by_cases h : i.val < 148469
            case pos =>
              have hir : i = (148468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148468
            case neg =>
              by_cases h : i.val < 148470
              case pos =>
                have hir : i = (148469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148469
              case neg =>
                have hir : i = (148470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148470
        case neg =>
          by_cases h : i.val < 148474
          case pos =>
            by_cases h : i.val < 148472
            case pos =>
              have hir : i = (148471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148471
            case neg =>
              by_cases h : i.val < 148473
              case pos =>
                have hir : i = (148472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148472
              case neg =>
                have hir : i = (148473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148473
          case neg =>
            by_cases h : i.val < 148475
            case pos =>
              have hir : i = (148474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148474
            case neg =>
              by_cases h : i.val < 148476
              case pos =>
                have hir : i = (148475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148475
              case neg =>
                have hir : i = (148476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148476
      case neg =>
        by_cases h : i.val < 148483
        case pos =>
          by_cases h : i.val < 148480
          case pos =>
            by_cases h : i.val < 148478
            case pos =>
              have hir : i = (148477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148477
            case neg =>
              by_cases h : i.val < 148479
              case pos =>
                have hir : i = (148478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148478
              case neg =>
                have hir : i = (148479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148479
          case neg =>
            by_cases h : i.val < 148481
            case pos =>
              have hir : i = (148480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148480
            case neg =>
              by_cases h : i.val < 148482
              case pos =>
                have hir : i = (148481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148481
              case neg =>
                have hir : i = (148482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148482
        case neg =>
          by_cases h : i.val < 148486
          case pos =>
            by_cases h : i.val < 148484
            case pos =>
              have hir : i = (148483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148483
            case neg =>
              by_cases h : i.val < 148485
              case pos =>
                have hir : i = (148484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148484
              case neg =>
                have hir : i = (148485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148485
          case neg =>
            by_cases h : i.val < 148488
            case pos =>
              by_cases h : i.val < 148487
              case pos =>
                have hir : i = (148486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148486
              case neg =>
                have hir : i = (148487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148487
            case neg =>
              by_cases h : i.val < 148489
              case pos =>
                have hir : i = (148488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148488
              case neg =>
                have hir : i = (148489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148489
  case neg =>
    by_cases h : i.val < 148515
    case pos =>
      by_cases h : i.val < 148502
      case pos =>
        by_cases h : i.val < 148496
        case pos =>
          by_cases h : i.val < 148493
          case pos =>
            by_cases h : i.val < 148491
            case pos =>
              have hir : i = (148490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148490
            case neg =>
              by_cases h : i.val < 148492
              case pos =>
                have hir : i = (148491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148491
              case neg =>
                have hir : i = (148492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148492
          case neg =>
            by_cases h : i.val < 148494
            case pos =>
              have hir : i = (148493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148493
            case neg =>
              by_cases h : i.val < 148495
              case pos =>
                have hir : i = (148494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148494
              case neg =>
                have hir : i = (148495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148495
        case neg =>
          by_cases h : i.val < 148499
          case pos =>
            by_cases h : i.val < 148497
            case pos =>
              have hir : i = (148496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148496
            case neg =>
              by_cases h : i.val < 148498
              case pos =>
                have hir : i = (148497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148497
              case neg =>
                have hir : i = (148498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148498
          case neg =>
            by_cases h : i.val < 148500
            case pos =>
              have hir : i = (148499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148499
            case neg =>
              by_cases h : i.val < 148501
              case pos =>
                have hir : i = (148500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148500
              case neg =>
                have hir : i = (148501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148501
      case neg =>
        by_cases h : i.val < 148508
        case pos =>
          by_cases h : i.val < 148505
          case pos =>
            by_cases h : i.val < 148503
            case pos =>
              have hir : i = (148502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148502
            case neg =>
              by_cases h : i.val < 148504
              case pos =>
                have hir : i = (148503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148503
              case neg =>
                have hir : i = (148504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148504
          case neg =>
            by_cases h : i.val < 148506
            case pos =>
              have hir : i = (148505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148505
            case neg =>
              by_cases h : i.val < 148507
              case pos =>
                have hir : i = (148506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148506
              case neg =>
                have hir : i = (148507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148507
        case neg =>
          by_cases h : i.val < 148511
          case pos =>
            by_cases h : i.val < 148509
            case pos =>
              have hir : i = (148508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148508
            case neg =>
              by_cases h : i.val < 148510
              case pos =>
                have hir : i = (148509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148509
              case neg =>
                have hir : i = (148510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148510
          case neg =>
            by_cases h : i.val < 148513
            case pos =>
              by_cases h : i.val < 148512
              case pos =>
                have hir : i = (148511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148511
              case neg =>
                have hir : i = (148512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148512
            case neg =>
              by_cases h : i.val < 148514
              case pos =>
                have hir : i = (148513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148513
              case neg =>
                have hir : i = (148514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148514
    case neg =>
      by_cases h : i.val < 148527
      case pos =>
        by_cases h : i.val < 148521
        case pos =>
          by_cases h : i.val < 148518
          case pos =>
            by_cases h : i.val < 148516
            case pos =>
              have hir : i = (148515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148515
            case neg =>
              by_cases h : i.val < 148517
              case pos =>
                have hir : i = (148516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148516
              case neg =>
                have hir : i = (148517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148517
          case neg =>
            by_cases h : i.val < 148519
            case pos =>
              have hir : i = (148518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148518
            case neg =>
              by_cases h : i.val < 148520
              case pos =>
                have hir : i = (148519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148519
              case neg =>
                have hir : i = (148520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148520
        case neg =>
          by_cases h : i.val < 148524
          case pos =>
            by_cases h : i.val < 148522
            case pos =>
              have hir : i = (148521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148521
            case neg =>
              by_cases h : i.val < 148523
              case pos =>
                have hir : i = (148522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148522
              case neg =>
                have hir : i = (148523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148523
          case neg =>
            by_cases h : i.val < 148525
            case pos =>
              have hir : i = (148524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148524
            case neg =>
              by_cases h : i.val < 148526
              case pos =>
                have hir : i = (148525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148525
              case neg =>
                have hir : i = (148526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148526
      case neg =>
        by_cases h : i.val < 148533
        case pos =>
          by_cases h : i.val < 148530
          case pos =>
            by_cases h : i.val < 148528
            case pos =>
              have hir : i = (148527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148527
            case neg =>
              by_cases h : i.val < 148529
              case pos =>
                have hir : i = (148528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148528
              case neg =>
                have hir : i = (148529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148529
          case neg =>
            by_cases h : i.val < 148531
            case pos =>
              have hir : i = (148530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148530
            case neg =>
              by_cases h : i.val < 148532
              case pos =>
                have hir : i = (148531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148531
              case neg =>
                have hir : i = (148532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148532
        case neg =>
          by_cases h : i.val < 148536
          case pos =>
            by_cases h : i.val < 148534
            case pos =>
              have hir : i = (148533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148533
            case neg =>
              by_cases h : i.val < 148535
              case pos =>
                have hir : i = (148534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148534
              case neg =>
                have hir : i = (148535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148535
          case neg =>
            by_cases h : i.val < 148538
            case pos =>
              by_cases h : i.val < 148537
              case pos =>
                have hir : i = (148536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148536
              case neg =>
                have hir : i = (148537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148537
            case neg =>
              by_cases h : i.val < 148539
              case pos =>
                have hir : i = (148538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148538
              case neg =>
                have hir : i = (148539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I148

/-- The complete scalar relation interval [148540,148640). -/
theorem I149 (i : Fin 149155) (hlo : 148540 ≤ i.val) (hhi : i.val < 148640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 148590
  case pos =>
    by_cases h : i.val < 148565
    case pos =>
      by_cases h : i.val < 148552
      case pos =>
        by_cases h : i.val < 148546
        case pos =>
          by_cases h : i.val < 148543
          case pos =>
            by_cases h : i.val < 148541
            case pos =>
              have hir : i = (148540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148540
            case neg =>
              by_cases h : i.val < 148542
              case pos =>
                have hir : i = (148541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148541
              case neg =>
                have hir : i = (148542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148542
          case neg =>
            by_cases h : i.val < 148544
            case pos =>
              have hir : i = (148543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148543
            case neg =>
              by_cases h : i.val < 148545
              case pos =>
                have hir : i = (148544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148544
              case neg =>
                have hir : i = (148545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148545
        case neg =>
          by_cases h : i.val < 148549
          case pos =>
            by_cases h : i.val < 148547
            case pos =>
              have hir : i = (148546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148546
            case neg =>
              by_cases h : i.val < 148548
              case pos =>
                have hir : i = (148547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148547
              case neg =>
                have hir : i = (148548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148548
          case neg =>
            by_cases h : i.val < 148550
            case pos =>
              have hir : i = (148549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148549
            case neg =>
              by_cases h : i.val < 148551
              case pos =>
                have hir : i = (148550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148550
              case neg =>
                have hir : i = (148551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148551
      case neg =>
        by_cases h : i.val < 148558
        case pos =>
          by_cases h : i.val < 148555
          case pos =>
            by_cases h : i.val < 148553
            case pos =>
              have hir : i = (148552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148552
            case neg =>
              by_cases h : i.val < 148554
              case pos =>
                have hir : i = (148553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148553
              case neg =>
                have hir : i = (148554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148554
          case neg =>
            by_cases h : i.val < 148556
            case pos =>
              have hir : i = (148555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148555
            case neg =>
              by_cases h : i.val < 148557
              case pos =>
                have hir : i = (148556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148556
              case neg =>
                have hir : i = (148557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148557
        case neg =>
          by_cases h : i.val < 148561
          case pos =>
            by_cases h : i.val < 148559
            case pos =>
              have hir : i = (148558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148558
            case neg =>
              by_cases h : i.val < 148560
              case pos =>
                have hir : i = (148559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148559
              case neg =>
                have hir : i = (148560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148560
          case neg =>
            by_cases h : i.val < 148563
            case pos =>
              by_cases h : i.val < 148562
              case pos =>
                have hir : i = (148561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148561
              case neg =>
                have hir : i = (148562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148562
            case neg =>
              by_cases h : i.val < 148564
              case pos =>
                have hir : i = (148563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148563
              case neg =>
                have hir : i = (148564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148564
    case neg =>
      by_cases h : i.val < 148577
      case pos =>
        by_cases h : i.val < 148571
        case pos =>
          by_cases h : i.val < 148568
          case pos =>
            by_cases h : i.val < 148566
            case pos =>
              have hir : i = (148565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148565
            case neg =>
              by_cases h : i.val < 148567
              case pos =>
                have hir : i = (148566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148566
              case neg =>
                have hir : i = (148567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148567
          case neg =>
            by_cases h : i.val < 148569
            case pos =>
              have hir : i = (148568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148568
            case neg =>
              by_cases h : i.val < 148570
              case pos =>
                have hir : i = (148569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148569
              case neg =>
                have hir : i = (148570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148570
        case neg =>
          by_cases h : i.val < 148574
          case pos =>
            by_cases h : i.val < 148572
            case pos =>
              have hir : i = (148571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148571
            case neg =>
              by_cases h : i.val < 148573
              case pos =>
                have hir : i = (148572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148572
              case neg =>
                have hir : i = (148573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148573
          case neg =>
            by_cases h : i.val < 148575
            case pos =>
              have hir : i = (148574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148574
            case neg =>
              by_cases h : i.val < 148576
              case pos =>
                have hir : i = (148575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148575
              case neg =>
                have hir : i = (148576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148576
      case neg =>
        by_cases h : i.val < 148583
        case pos =>
          by_cases h : i.val < 148580
          case pos =>
            by_cases h : i.val < 148578
            case pos =>
              have hir : i = (148577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148577
            case neg =>
              by_cases h : i.val < 148579
              case pos =>
                have hir : i = (148578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148578
              case neg =>
                have hir : i = (148579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148579
          case neg =>
            by_cases h : i.val < 148581
            case pos =>
              have hir : i = (148580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148580
            case neg =>
              by_cases h : i.val < 148582
              case pos =>
                have hir : i = (148581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148581
              case neg =>
                have hir : i = (148582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148582
        case neg =>
          by_cases h : i.val < 148586
          case pos =>
            by_cases h : i.val < 148584
            case pos =>
              have hir : i = (148583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148583
            case neg =>
              by_cases h : i.val < 148585
              case pos =>
                have hir : i = (148584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148584
              case neg =>
                have hir : i = (148585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148585
          case neg =>
            by_cases h : i.val < 148588
            case pos =>
              by_cases h : i.val < 148587
              case pos =>
                have hir : i = (148586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148586
              case neg =>
                have hir : i = (148587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148587
            case neg =>
              by_cases h : i.val < 148589
              case pos =>
                have hir : i = (148588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148588
              case neg =>
                have hir : i = (148589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148589
  case neg =>
    by_cases h : i.val < 148615
    case pos =>
      by_cases h : i.val < 148602
      case pos =>
        by_cases h : i.val < 148596
        case pos =>
          by_cases h : i.val < 148593
          case pos =>
            by_cases h : i.val < 148591
            case pos =>
              have hir : i = (148590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148590
            case neg =>
              by_cases h : i.val < 148592
              case pos =>
                have hir : i = (148591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148591
              case neg =>
                have hir : i = (148592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148592
          case neg =>
            by_cases h : i.val < 148594
            case pos =>
              have hir : i = (148593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148593
            case neg =>
              by_cases h : i.val < 148595
              case pos =>
                have hir : i = (148594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148594
              case neg =>
                have hir : i = (148595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148595
        case neg =>
          by_cases h : i.val < 148599
          case pos =>
            by_cases h : i.val < 148597
            case pos =>
              have hir : i = (148596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148596
            case neg =>
              by_cases h : i.val < 148598
              case pos =>
                have hir : i = (148597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148597
              case neg =>
                have hir : i = (148598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148598
          case neg =>
            by_cases h : i.val < 148600
            case pos =>
              have hir : i = (148599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148599
            case neg =>
              by_cases h : i.val < 148601
              case pos =>
                have hir : i = (148600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148600
              case neg =>
                have hir : i = (148601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148601
      case neg =>
        by_cases h : i.val < 148608
        case pos =>
          by_cases h : i.val < 148605
          case pos =>
            by_cases h : i.val < 148603
            case pos =>
              have hir : i = (148602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148602
            case neg =>
              by_cases h : i.val < 148604
              case pos =>
                have hir : i = (148603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148603
              case neg =>
                have hir : i = (148604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148604
          case neg =>
            by_cases h : i.val < 148606
            case pos =>
              have hir : i = (148605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148605
            case neg =>
              by_cases h : i.val < 148607
              case pos =>
                have hir : i = (148606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148606
              case neg =>
                have hir : i = (148607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148607
        case neg =>
          by_cases h : i.val < 148611
          case pos =>
            by_cases h : i.val < 148609
            case pos =>
              have hir : i = (148608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148608
            case neg =>
              by_cases h : i.val < 148610
              case pos =>
                have hir : i = (148609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148609
              case neg =>
                have hir : i = (148610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148610
          case neg =>
            by_cases h : i.val < 148613
            case pos =>
              by_cases h : i.val < 148612
              case pos =>
                have hir : i = (148611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148611
              case neg =>
                have hir : i = (148612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148612
            case neg =>
              by_cases h : i.val < 148614
              case pos =>
                have hir : i = (148613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148613
              case neg =>
                have hir : i = (148614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148614
    case neg =>
      by_cases h : i.val < 148627
      case pos =>
        by_cases h : i.val < 148621
        case pos =>
          by_cases h : i.val < 148618
          case pos =>
            by_cases h : i.val < 148616
            case pos =>
              have hir : i = (148615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148615
            case neg =>
              by_cases h : i.val < 148617
              case pos =>
                have hir : i = (148616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148616
              case neg =>
                have hir : i = (148617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148617
          case neg =>
            by_cases h : i.val < 148619
            case pos =>
              have hir : i = (148618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148618
            case neg =>
              by_cases h : i.val < 148620
              case pos =>
                have hir : i = (148619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148619
              case neg =>
                have hir : i = (148620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148620
        case neg =>
          by_cases h : i.val < 148624
          case pos =>
            by_cases h : i.val < 148622
            case pos =>
              have hir : i = (148621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148621
            case neg =>
              by_cases h : i.val < 148623
              case pos =>
                have hir : i = (148622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148622
              case neg =>
                have hir : i = (148623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148623
          case neg =>
            by_cases h : i.val < 148625
            case pos =>
              have hir : i = (148624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148624
            case neg =>
              by_cases h : i.val < 148626
              case pos =>
                have hir : i = (148625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148625
              case neg =>
                have hir : i = (148626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148626
      case neg =>
        by_cases h : i.val < 148633
        case pos =>
          by_cases h : i.val < 148630
          case pos =>
            by_cases h : i.val < 148628
            case pos =>
              have hir : i = (148627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148627
            case neg =>
              by_cases h : i.val < 148629
              case pos =>
                have hir : i = (148628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148628
              case neg =>
                have hir : i = (148629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148629
          case neg =>
            by_cases h : i.val < 148631
            case pos =>
              have hir : i = (148630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148630
            case neg =>
              by_cases h : i.val < 148632
              case pos =>
                have hir : i = (148631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148631
              case neg =>
                have hir : i = (148632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148632
        case neg =>
          by_cases h : i.val < 148636
          case pos =>
            by_cases h : i.val < 148634
            case pos =>
              have hir : i = (148633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148633
            case neg =>
              by_cases h : i.val < 148635
              case pos =>
                have hir : i = (148634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148634
              case neg =>
                have hir : i = (148635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148635
          case neg =>
            by_cases h : i.val < 148638
            case pos =>
              by_cases h : i.val < 148637
              case pos =>
                have hir : i = (148636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148636
              case neg =>
                have hir : i = (148637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148637
            case neg =>
              by_cases h : i.val < 148639
              case pos =>
                have hir : i = (148638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148638
              case neg =>
                have hir : i = (148639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I149

end Elkies28.K28ScalarFactorization.Intervals
