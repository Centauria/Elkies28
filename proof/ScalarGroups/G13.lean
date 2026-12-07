import ScalarRows.H129
import ScalarRows.H130
import ScalarRows.H131
import ScalarRows.H132
import ScalarRows.H133
import ScalarRows.H134
import ScalarRows.H135
import ScalarRows.H136
import ScalarRows.H137
import ScalarRows.H138
import ScalarRows.H139

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [146640,146740). -/
theorem I130 (i : Fin 149155) (hlo : 146640 ≤ i.val) (hhi : i.val < 146740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 146690
  case pos =>
    by_cases h : i.val < 146665
    case pos =>
      by_cases h : i.val < 146652
      case pos =>
        by_cases h : i.val < 146646
        case pos =>
          by_cases h : i.val < 146643
          case pos =>
            by_cases h : i.val < 146641
            case pos =>
              have hir : i = (146640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146640
            case neg =>
              by_cases h : i.val < 146642
              case pos =>
                have hir : i = (146641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146641
              case neg =>
                have hir : i = (146642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146642
          case neg =>
            by_cases h : i.val < 146644
            case pos =>
              have hir : i = (146643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146643
            case neg =>
              by_cases h : i.val < 146645
              case pos =>
                have hir : i = (146644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146644
              case neg =>
                have hir : i = (146645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146645
        case neg =>
          by_cases h : i.val < 146649
          case pos =>
            by_cases h : i.val < 146647
            case pos =>
              have hir : i = (146646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146646
            case neg =>
              by_cases h : i.val < 146648
              case pos =>
                have hir : i = (146647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146647
              case neg =>
                have hir : i = (146648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146648
          case neg =>
            by_cases h : i.val < 146650
            case pos =>
              have hir : i = (146649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146649
            case neg =>
              by_cases h : i.val < 146651
              case pos =>
                have hir : i = (146650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146650
              case neg =>
                have hir : i = (146651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146651
      case neg =>
        by_cases h : i.val < 146658
        case pos =>
          by_cases h : i.val < 146655
          case pos =>
            by_cases h : i.val < 146653
            case pos =>
              have hir : i = (146652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146652
            case neg =>
              by_cases h : i.val < 146654
              case pos =>
                have hir : i = (146653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146653
              case neg =>
                have hir : i = (146654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146654
          case neg =>
            by_cases h : i.val < 146656
            case pos =>
              have hir : i = (146655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146655
            case neg =>
              by_cases h : i.val < 146657
              case pos =>
                have hir : i = (146656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146656
              case neg =>
                have hir : i = (146657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146657
        case neg =>
          by_cases h : i.val < 146661
          case pos =>
            by_cases h : i.val < 146659
            case pos =>
              have hir : i = (146658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146658
            case neg =>
              by_cases h : i.val < 146660
              case pos =>
                have hir : i = (146659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146659
              case neg =>
                have hir : i = (146660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146660
          case neg =>
            by_cases h : i.val < 146663
            case pos =>
              by_cases h : i.val < 146662
              case pos =>
                have hir : i = (146661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146661
              case neg =>
                have hir : i = (146662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146662
            case neg =>
              by_cases h : i.val < 146664
              case pos =>
                have hir : i = (146663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146663
              case neg =>
                have hir : i = (146664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146664
    case neg =>
      by_cases h : i.val < 146677
      case pos =>
        by_cases h : i.val < 146671
        case pos =>
          by_cases h : i.val < 146668
          case pos =>
            by_cases h : i.val < 146666
            case pos =>
              have hir : i = (146665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146665
            case neg =>
              by_cases h : i.val < 146667
              case pos =>
                have hir : i = (146666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146666
              case neg =>
                have hir : i = (146667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146667
          case neg =>
            by_cases h : i.val < 146669
            case pos =>
              have hir : i = (146668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146668
            case neg =>
              by_cases h : i.val < 146670
              case pos =>
                have hir : i = (146669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146669
              case neg =>
                have hir : i = (146670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146670
        case neg =>
          by_cases h : i.val < 146674
          case pos =>
            by_cases h : i.val < 146672
            case pos =>
              have hir : i = (146671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146671
            case neg =>
              by_cases h : i.val < 146673
              case pos =>
                have hir : i = (146672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146672
              case neg =>
                have hir : i = (146673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146673
          case neg =>
            by_cases h : i.val < 146675
            case pos =>
              have hir : i = (146674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146674
            case neg =>
              by_cases h : i.val < 146676
              case pos =>
                have hir : i = (146675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146675
              case neg =>
                have hir : i = (146676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146676
      case neg =>
        by_cases h : i.val < 146683
        case pos =>
          by_cases h : i.val < 146680
          case pos =>
            by_cases h : i.val < 146678
            case pos =>
              have hir : i = (146677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146677
            case neg =>
              by_cases h : i.val < 146679
              case pos =>
                have hir : i = (146678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146678
              case neg =>
                have hir : i = (146679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146679
          case neg =>
            by_cases h : i.val < 146681
            case pos =>
              have hir : i = (146680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146680
            case neg =>
              by_cases h : i.val < 146682
              case pos =>
                have hir : i = (146681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146681
              case neg =>
                have hir : i = (146682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146682
        case neg =>
          by_cases h : i.val < 146686
          case pos =>
            by_cases h : i.val < 146684
            case pos =>
              have hir : i = (146683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146683
            case neg =>
              by_cases h : i.val < 146685
              case pos =>
                have hir : i = (146684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146684
              case neg =>
                have hir : i = (146685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146685
          case neg =>
            by_cases h : i.val < 146688
            case pos =>
              by_cases h : i.val < 146687
              case pos =>
                have hir : i = (146686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146686
              case neg =>
                have hir : i = (146687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146687
            case neg =>
              by_cases h : i.val < 146689
              case pos =>
                have hir : i = (146688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146688
              case neg =>
                have hir : i = (146689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146689
  case neg =>
    by_cases h : i.val < 146715
    case pos =>
      by_cases h : i.val < 146702
      case pos =>
        by_cases h : i.val < 146696
        case pos =>
          by_cases h : i.val < 146693
          case pos =>
            by_cases h : i.val < 146691
            case pos =>
              have hir : i = (146690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146690
            case neg =>
              by_cases h : i.val < 146692
              case pos =>
                have hir : i = (146691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146691
              case neg =>
                have hir : i = (146692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146692
          case neg =>
            by_cases h : i.val < 146694
            case pos =>
              have hir : i = (146693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146693
            case neg =>
              by_cases h : i.val < 146695
              case pos =>
                have hir : i = (146694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146694
              case neg =>
                have hir : i = (146695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146695
        case neg =>
          by_cases h : i.val < 146699
          case pos =>
            by_cases h : i.val < 146697
            case pos =>
              have hir : i = (146696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146696
            case neg =>
              by_cases h : i.val < 146698
              case pos =>
                have hir : i = (146697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146697
              case neg =>
                have hir : i = (146698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146698
          case neg =>
            by_cases h : i.val < 146700
            case pos =>
              have hir : i = (146699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146699
            case neg =>
              by_cases h : i.val < 146701
              case pos =>
                have hir : i = (146700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146700
              case neg =>
                have hir : i = (146701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146701
      case neg =>
        by_cases h : i.val < 146708
        case pos =>
          by_cases h : i.val < 146705
          case pos =>
            by_cases h : i.val < 146703
            case pos =>
              have hir : i = (146702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146702
            case neg =>
              by_cases h : i.val < 146704
              case pos =>
                have hir : i = (146703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146703
              case neg =>
                have hir : i = (146704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146704
          case neg =>
            by_cases h : i.val < 146706
            case pos =>
              have hir : i = (146705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146705
            case neg =>
              by_cases h : i.val < 146707
              case pos =>
                have hir : i = (146706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146706
              case neg =>
                have hir : i = (146707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146707
        case neg =>
          by_cases h : i.val < 146711
          case pos =>
            by_cases h : i.val < 146709
            case pos =>
              have hir : i = (146708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146708
            case neg =>
              by_cases h : i.val < 146710
              case pos =>
                have hir : i = (146709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146709
              case neg =>
                have hir : i = (146710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146710
          case neg =>
            by_cases h : i.val < 146713
            case pos =>
              by_cases h : i.val < 146712
              case pos =>
                have hir : i = (146711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146711
              case neg =>
                have hir : i = (146712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146712
            case neg =>
              by_cases h : i.val < 146714
              case pos =>
                have hir : i = (146713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146713
              case neg =>
                have hir : i = (146714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146714
    case neg =>
      by_cases h : i.val < 146727
      case pos =>
        by_cases h : i.val < 146721
        case pos =>
          by_cases h : i.val < 146718
          case pos =>
            by_cases h : i.val < 146716
            case pos =>
              have hir : i = (146715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146715
            case neg =>
              by_cases h : i.val < 146717
              case pos =>
                have hir : i = (146716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146716
              case neg =>
                have hir : i = (146717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146717
          case neg =>
            by_cases h : i.val < 146719
            case pos =>
              have hir : i = (146718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146718
            case neg =>
              by_cases h : i.val < 146720
              case pos =>
                have hir : i = (146719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146719
              case neg =>
                have hir : i = (146720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146720
        case neg =>
          by_cases h : i.val < 146724
          case pos =>
            by_cases h : i.val < 146722
            case pos =>
              have hir : i = (146721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146721
            case neg =>
              by_cases h : i.val < 146723
              case pos =>
                have hir : i = (146722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146722
              case neg =>
                have hir : i = (146723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146723
          case neg =>
            by_cases h : i.val < 146725
            case pos =>
              have hir : i = (146724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146724
            case neg =>
              by_cases h : i.val < 146726
              case pos =>
                have hir : i = (146725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146725
              case neg =>
                have hir : i = (146726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146726
      case neg =>
        by_cases h : i.val < 146733
        case pos =>
          by_cases h : i.val < 146730
          case pos =>
            by_cases h : i.val < 146728
            case pos =>
              have hir : i = (146727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146727
            case neg =>
              by_cases h : i.val < 146729
              case pos =>
                have hir : i = (146728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146728
              case neg =>
                have hir : i = (146729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146729
          case neg =>
            by_cases h : i.val < 146731
            case pos =>
              have hir : i = (146730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146730
            case neg =>
              by_cases h : i.val < 146732
              case pos =>
                have hir : i = (146731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146731
              case neg =>
                have hir : i = (146732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146732
        case neg =>
          by_cases h : i.val < 146736
          case pos =>
            by_cases h : i.val < 146734
            case pos =>
              have hir : i = (146733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146733
            case neg =>
              by_cases h : i.val < 146735
              case pos =>
                have hir : i = (146734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146734
              case neg =>
                have hir : i = (146735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146735
          case neg =>
            by_cases h : i.val < 146738
            case pos =>
              by_cases h : i.val < 146737
              case pos =>
                have hir : i = (146736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146736
              case neg =>
                have hir : i = (146737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146737
            case neg =>
              by_cases h : i.val < 146739
              case pos =>
                have hir : i = (146738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146738
              case neg =>
                have hir : i = (146739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I130

/-- The complete scalar relation interval [146740,146840). -/
theorem I131 (i : Fin 149155) (hlo : 146740 ≤ i.val) (hhi : i.val < 146840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 146790
  case pos =>
    by_cases h : i.val < 146765
    case pos =>
      by_cases h : i.val < 146752
      case pos =>
        by_cases h : i.val < 146746
        case pos =>
          by_cases h : i.val < 146743
          case pos =>
            by_cases h : i.val < 146741
            case pos =>
              have hir : i = (146740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146740
            case neg =>
              by_cases h : i.val < 146742
              case pos =>
                have hir : i = (146741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146741
              case neg =>
                have hir : i = (146742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146742
          case neg =>
            by_cases h : i.val < 146744
            case pos =>
              have hir : i = (146743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146743
            case neg =>
              by_cases h : i.val < 146745
              case pos =>
                have hir : i = (146744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146744
              case neg =>
                have hir : i = (146745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146745
        case neg =>
          by_cases h : i.val < 146749
          case pos =>
            by_cases h : i.val < 146747
            case pos =>
              have hir : i = (146746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146746
            case neg =>
              by_cases h : i.val < 146748
              case pos =>
                have hir : i = (146747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146747
              case neg =>
                have hir : i = (146748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146748
          case neg =>
            by_cases h : i.val < 146750
            case pos =>
              have hir : i = (146749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146749
            case neg =>
              by_cases h : i.val < 146751
              case pos =>
                have hir : i = (146750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146750
              case neg =>
                have hir : i = (146751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146751
      case neg =>
        by_cases h : i.val < 146758
        case pos =>
          by_cases h : i.val < 146755
          case pos =>
            by_cases h : i.val < 146753
            case pos =>
              have hir : i = (146752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146752
            case neg =>
              by_cases h : i.val < 146754
              case pos =>
                have hir : i = (146753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146753
              case neg =>
                have hir : i = (146754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146754
          case neg =>
            by_cases h : i.val < 146756
            case pos =>
              have hir : i = (146755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146755
            case neg =>
              by_cases h : i.val < 146757
              case pos =>
                have hir : i = (146756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146756
              case neg =>
                have hir : i = (146757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146757
        case neg =>
          by_cases h : i.val < 146761
          case pos =>
            by_cases h : i.val < 146759
            case pos =>
              have hir : i = (146758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146758
            case neg =>
              by_cases h : i.val < 146760
              case pos =>
                have hir : i = (146759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146759
              case neg =>
                have hir : i = (146760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146760
          case neg =>
            by_cases h : i.val < 146763
            case pos =>
              by_cases h : i.val < 146762
              case pos =>
                have hir : i = (146761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146761
              case neg =>
                have hir : i = (146762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146762
            case neg =>
              by_cases h : i.val < 146764
              case pos =>
                have hir : i = (146763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146763
              case neg =>
                have hir : i = (146764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146764
    case neg =>
      by_cases h : i.val < 146777
      case pos =>
        by_cases h : i.val < 146771
        case pos =>
          by_cases h : i.val < 146768
          case pos =>
            by_cases h : i.val < 146766
            case pos =>
              have hir : i = (146765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146765
            case neg =>
              by_cases h : i.val < 146767
              case pos =>
                have hir : i = (146766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146766
              case neg =>
                have hir : i = (146767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146767
          case neg =>
            by_cases h : i.val < 146769
            case pos =>
              have hir : i = (146768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146768
            case neg =>
              by_cases h : i.val < 146770
              case pos =>
                have hir : i = (146769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146769
              case neg =>
                have hir : i = (146770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146770
        case neg =>
          by_cases h : i.val < 146774
          case pos =>
            by_cases h : i.val < 146772
            case pos =>
              have hir : i = (146771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146771
            case neg =>
              by_cases h : i.val < 146773
              case pos =>
                have hir : i = (146772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146772
              case neg =>
                have hir : i = (146773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146773
          case neg =>
            by_cases h : i.val < 146775
            case pos =>
              have hir : i = (146774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146774
            case neg =>
              by_cases h : i.val < 146776
              case pos =>
                have hir : i = (146775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146775
              case neg =>
                have hir : i = (146776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146776
      case neg =>
        by_cases h : i.val < 146783
        case pos =>
          by_cases h : i.val < 146780
          case pos =>
            by_cases h : i.val < 146778
            case pos =>
              have hir : i = (146777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146777
            case neg =>
              by_cases h : i.val < 146779
              case pos =>
                have hir : i = (146778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146778
              case neg =>
                have hir : i = (146779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146779
          case neg =>
            by_cases h : i.val < 146781
            case pos =>
              have hir : i = (146780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146780
            case neg =>
              by_cases h : i.val < 146782
              case pos =>
                have hir : i = (146781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146781
              case neg =>
                have hir : i = (146782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146782
        case neg =>
          by_cases h : i.val < 146786
          case pos =>
            by_cases h : i.val < 146784
            case pos =>
              have hir : i = (146783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146783
            case neg =>
              by_cases h : i.val < 146785
              case pos =>
                have hir : i = (146784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146784
              case neg =>
                have hir : i = (146785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146785
          case neg =>
            by_cases h : i.val < 146788
            case pos =>
              by_cases h : i.val < 146787
              case pos =>
                have hir : i = (146786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146786
              case neg =>
                have hir : i = (146787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146787
            case neg =>
              by_cases h : i.val < 146789
              case pos =>
                have hir : i = (146788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146788
              case neg =>
                have hir : i = (146789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146789
  case neg =>
    by_cases h : i.val < 146815
    case pos =>
      by_cases h : i.val < 146802
      case pos =>
        by_cases h : i.val < 146796
        case pos =>
          by_cases h : i.val < 146793
          case pos =>
            by_cases h : i.val < 146791
            case pos =>
              have hir : i = (146790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146790
            case neg =>
              by_cases h : i.val < 146792
              case pos =>
                have hir : i = (146791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146791
              case neg =>
                have hir : i = (146792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146792
          case neg =>
            by_cases h : i.val < 146794
            case pos =>
              have hir : i = (146793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146793
            case neg =>
              by_cases h : i.val < 146795
              case pos =>
                have hir : i = (146794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146794
              case neg =>
                have hir : i = (146795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146795
        case neg =>
          by_cases h : i.val < 146799
          case pos =>
            by_cases h : i.val < 146797
            case pos =>
              have hir : i = (146796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146796
            case neg =>
              by_cases h : i.val < 146798
              case pos =>
                have hir : i = (146797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146797
              case neg =>
                have hir : i = (146798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146798
          case neg =>
            by_cases h : i.val < 146800
            case pos =>
              have hir : i = (146799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146799
            case neg =>
              by_cases h : i.val < 146801
              case pos =>
                have hir : i = (146800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146800
              case neg =>
                have hir : i = (146801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146801
      case neg =>
        by_cases h : i.val < 146808
        case pos =>
          by_cases h : i.val < 146805
          case pos =>
            by_cases h : i.val < 146803
            case pos =>
              have hir : i = (146802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146802
            case neg =>
              by_cases h : i.val < 146804
              case pos =>
                have hir : i = (146803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146803
              case neg =>
                have hir : i = (146804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146804
          case neg =>
            by_cases h : i.val < 146806
            case pos =>
              have hir : i = (146805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146805
            case neg =>
              by_cases h : i.val < 146807
              case pos =>
                have hir : i = (146806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146806
              case neg =>
                have hir : i = (146807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146807
        case neg =>
          by_cases h : i.val < 146811
          case pos =>
            by_cases h : i.val < 146809
            case pos =>
              have hir : i = (146808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146808
            case neg =>
              by_cases h : i.val < 146810
              case pos =>
                have hir : i = (146809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146809
              case neg =>
                have hir : i = (146810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146810
          case neg =>
            by_cases h : i.val < 146813
            case pos =>
              by_cases h : i.val < 146812
              case pos =>
                have hir : i = (146811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146811
              case neg =>
                have hir : i = (146812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146812
            case neg =>
              by_cases h : i.val < 146814
              case pos =>
                have hir : i = (146813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146813
              case neg =>
                have hir : i = (146814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146814
    case neg =>
      by_cases h : i.val < 146827
      case pos =>
        by_cases h : i.val < 146821
        case pos =>
          by_cases h : i.val < 146818
          case pos =>
            by_cases h : i.val < 146816
            case pos =>
              have hir : i = (146815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146815
            case neg =>
              by_cases h : i.val < 146817
              case pos =>
                have hir : i = (146816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146816
              case neg =>
                have hir : i = (146817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146817
          case neg =>
            by_cases h : i.val < 146819
            case pos =>
              have hir : i = (146818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146818
            case neg =>
              by_cases h : i.val < 146820
              case pos =>
                have hir : i = (146819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146819
              case neg =>
                have hir : i = (146820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146820
        case neg =>
          by_cases h : i.val < 146824
          case pos =>
            by_cases h : i.val < 146822
            case pos =>
              have hir : i = (146821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146821
            case neg =>
              by_cases h : i.val < 146823
              case pos =>
                have hir : i = (146822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146822
              case neg =>
                have hir : i = (146823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146823
          case neg =>
            by_cases h : i.val < 146825
            case pos =>
              have hir : i = (146824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146824
            case neg =>
              by_cases h : i.val < 146826
              case pos =>
                have hir : i = (146825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146825
              case neg =>
                have hir : i = (146826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146826
      case neg =>
        by_cases h : i.val < 146833
        case pos =>
          by_cases h : i.val < 146830
          case pos =>
            by_cases h : i.val < 146828
            case pos =>
              have hir : i = (146827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146827
            case neg =>
              by_cases h : i.val < 146829
              case pos =>
                have hir : i = (146828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146828
              case neg =>
                have hir : i = (146829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146829
          case neg =>
            by_cases h : i.val < 146831
            case pos =>
              have hir : i = (146830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146830
            case neg =>
              by_cases h : i.val < 146832
              case pos =>
                have hir : i = (146831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146831
              case neg =>
                have hir : i = (146832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146832
        case neg =>
          by_cases h : i.val < 146836
          case pos =>
            by_cases h : i.val < 146834
            case pos =>
              have hir : i = (146833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146833
            case neg =>
              by_cases h : i.val < 146835
              case pos =>
                have hir : i = (146834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146834
              case neg =>
                have hir : i = (146835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146835
          case neg =>
            by_cases h : i.val < 146838
            case pos =>
              by_cases h : i.val < 146837
              case pos =>
                have hir : i = (146836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146836
              case neg =>
                have hir : i = (146837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146837
            case neg =>
              by_cases h : i.val < 146839
              case pos =>
                have hir : i = (146838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146838
              case neg =>
                have hir : i = (146839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I131

/-- The complete scalar relation interval [146840,146940). -/
theorem I132 (i : Fin 149155) (hlo : 146840 ≤ i.val) (hhi : i.val < 146940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 146890
  case pos =>
    by_cases h : i.val < 146865
    case pos =>
      by_cases h : i.val < 146852
      case pos =>
        by_cases h : i.val < 146846
        case pos =>
          by_cases h : i.val < 146843
          case pos =>
            by_cases h : i.val < 146841
            case pos =>
              have hir : i = (146840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146840
            case neg =>
              by_cases h : i.val < 146842
              case pos =>
                have hir : i = (146841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146841
              case neg =>
                have hir : i = (146842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146842
          case neg =>
            by_cases h : i.val < 146844
            case pos =>
              have hir : i = (146843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146843
            case neg =>
              by_cases h : i.val < 146845
              case pos =>
                have hir : i = (146844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146844
              case neg =>
                have hir : i = (146845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146845
        case neg =>
          by_cases h : i.val < 146849
          case pos =>
            by_cases h : i.val < 146847
            case pos =>
              have hir : i = (146846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146846
            case neg =>
              by_cases h : i.val < 146848
              case pos =>
                have hir : i = (146847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146847
              case neg =>
                have hir : i = (146848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146848
          case neg =>
            by_cases h : i.val < 146850
            case pos =>
              have hir : i = (146849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146849
            case neg =>
              by_cases h : i.val < 146851
              case pos =>
                have hir : i = (146850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146850
              case neg =>
                have hir : i = (146851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146851
      case neg =>
        by_cases h : i.val < 146858
        case pos =>
          by_cases h : i.val < 146855
          case pos =>
            by_cases h : i.val < 146853
            case pos =>
              have hir : i = (146852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146852
            case neg =>
              by_cases h : i.val < 146854
              case pos =>
                have hir : i = (146853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146853
              case neg =>
                have hir : i = (146854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146854
          case neg =>
            by_cases h : i.val < 146856
            case pos =>
              have hir : i = (146855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146855
            case neg =>
              by_cases h : i.val < 146857
              case pos =>
                have hir : i = (146856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146856
              case neg =>
                have hir : i = (146857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146857
        case neg =>
          by_cases h : i.val < 146861
          case pos =>
            by_cases h : i.val < 146859
            case pos =>
              have hir : i = (146858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146858
            case neg =>
              by_cases h : i.val < 146860
              case pos =>
                have hir : i = (146859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146859
              case neg =>
                have hir : i = (146860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146860
          case neg =>
            by_cases h : i.val < 146863
            case pos =>
              by_cases h : i.val < 146862
              case pos =>
                have hir : i = (146861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146861
              case neg =>
                have hir : i = (146862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146862
            case neg =>
              by_cases h : i.val < 146864
              case pos =>
                have hir : i = (146863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146863
              case neg =>
                have hir : i = (146864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146864
    case neg =>
      by_cases h : i.val < 146877
      case pos =>
        by_cases h : i.val < 146871
        case pos =>
          by_cases h : i.val < 146868
          case pos =>
            by_cases h : i.val < 146866
            case pos =>
              have hir : i = (146865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146865
            case neg =>
              by_cases h : i.val < 146867
              case pos =>
                have hir : i = (146866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146866
              case neg =>
                have hir : i = (146867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146867
          case neg =>
            by_cases h : i.val < 146869
            case pos =>
              have hir : i = (146868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146868
            case neg =>
              by_cases h : i.val < 146870
              case pos =>
                have hir : i = (146869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146869
              case neg =>
                have hir : i = (146870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146870
        case neg =>
          by_cases h : i.val < 146874
          case pos =>
            by_cases h : i.val < 146872
            case pos =>
              have hir : i = (146871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146871
            case neg =>
              by_cases h : i.val < 146873
              case pos =>
                have hir : i = (146872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146872
              case neg =>
                have hir : i = (146873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146873
          case neg =>
            by_cases h : i.val < 146875
            case pos =>
              have hir : i = (146874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146874
            case neg =>
              by_cases h : i.val < 146876
              case pos =>
                have hir : i = (146875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146875
              case neg =>
                have hir : i = (146876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146876
      case neg =>
        by_cases h : i.val < 146883
        case pos =>
          by_cases h : i.val < 146880
          case pos =>
            by_cases h : i.val < 146878
            case pos =>
              have hir : i = (146877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146877
            case neg =>
              by_cases h : i.val < 146879
              case pos =>
                have hir : i = (146878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146878
              case neg =>
                have hir : i = (146879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146879
          case neg =>
            by_cases h : i.val < 146881
            case pos =>
              have hir : i = (146880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146880
            case neg =>
              by_cases h : i.val < 146882
              case pos =>
                have hir : i = (146881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146881
              case neg =>
                have hir : i = (146882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146882
        case neg =>
          by_cases h : i.val < 146886
          case pos =>
            by_cases h : i.val < 146884
            case pos =>
              have hir : i = (146883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146883
            case neg =>
              by_cases h : i.val < 146885
              case pos =>
                have hir : i = (146884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146884
              case neg =>
                have hir : i = (146885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146885
          case neg =>
            by_cases h : i.val < 146888
            case pos =>
              by_cases h : i.val < 146887
              case pos =>
                have hir : i = (146886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146886
              case neg =>
                have hir : i = (146887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146887
            case neg =>
              by_cases h : i.val < 146889
              case pos =>
                have hir : i = (146888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146888
              case neg =>
                have hir : i = (146889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146889
  case neg =>
    by_cases h : i.val < 146915
    case pos =>
      by_cases h : i.val < 146902
      case pos =>
        by_cases h : i.val < 146896
        case pos =>
          by_cases h : i.val < 146893
          case pos =>
            by_cases h : i.val < 146891
            case pos =>
              have hir : i = (146890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146890
            case neg =>
              by_cases h : i.val < 146892
              case pos =>
                have hir : i = (146891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146891
              case neg =>
                have hir : i = (146892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146892
          case neg =>
            by_cases h : i.val < 146894
            case pos =>
              have hir : i = (146893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146893
            case neg =>
              by_cases h : i.val < 146895
              case pos =>
                have hir : i = (146894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146894
              case neg =>
                have hir : i = (146895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146895
        case neg =>
          by_cases h : i.val < 146899
          case pos =>
            by_cases h : i.val < 146897
            case pos =>
              have hir : i = (146896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146896
            case neg =>
              by_cases h : i.val < 146898
              case pos =>
                have hir : i = (146897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146897
              case neg =>
                have hir : i = (146898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146898
          case neg =>
            by_cases h : i.val < 146900
            case pos =>
              have hir : i = (146899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146899
            case neg =>
              by_cases h : i.val < 146901
              case pos =>
                have hir : i = (146900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146900
              case neg =>
                have hir : i = (146901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146901
      case neg =>
        by_cases h : i.val < 146908
        case pos =>
          by_cases h : i.val < 146905
          case pos =>
            by_cases h : i.val < 146903
            case pos =>
              have hir : i = (146902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146902
            case neg =>
              by_cases h : i.val < 146904
              case pos =>
                have hir : i = (146903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146903
              case neg =>
                have hir : i = (146904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146904
          case neg =>
            by_cases h : i.val < 146906
            case pos =>
              have hir : i = (146905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146905
            case neg =>
              by_cases h : i.val < 146907
              case pos =>
                have hir : i = (146906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146906
              case neg =>
                have hir : i = (146907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146907
        case neg =>
          by_cases h : i.val < 146911
          case pos =>
            by_cases h : i.val < 146909
            case pos =>
              have hir : i = (146908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146908
            case neg =>
              by_cases h : i.val < 146910
              case pos =>
                have hir : i = (146909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146909
              case neg =>
                have hir : i = (146910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146910
          case neg =>
            by_cases h : i.val < 146913
            case pos =>
              by_cases h : i.val < 146912
              case pos =>
                have hir : i = (146911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146911
              case neg =>
                have hir : i = (146912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146912
            case neg =>
              by_cases h : i.val < 146914
              case pos =>
                have hir : i = (146913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146913
              case neg =>
                have hir : i = (146914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146914
    case neg =>
      by_cases h : i.val < 146927
      case pos =>
        by_cases h : i.val < 146921
        case pos =>
          by_cases h : i.val < 146918
          case pos =>
            by_cases h : i.val < 146916
            case pos =>
              have hir : i = (146915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146915
            case neg =>
              by_cases h : i.val < 146917
              case pos =>
                have hir : i = (146916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146916
              case neg =>
                have hir : i = (146917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146917
          case neg =>
            by_cases h : i.val < 146919
            case pos =>
              have hir : i = (146918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146918
            case neg =>
              by_cases h : i.val < 146920
              case pos =>
                have hir : i = (146919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146919
              case neg =>
                have hir : i = (146920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146920
        case neg =>
          by_cases h : i.val < 146924
          case pos =>
            by_cases h : i.val < 146922
            case pos =>
              have hir : i = (146921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146921
            case neg =>
              by_cases h : i.val < 146923
              case pos =>
                have hir : i = (146922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146922
              case neg =>
                have hir : i = (146923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146923
          case neg =>
            by_cases h : i.val < 146925
            case pos =>
              have hir : i = (146924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146924
            case neg =>
              by_cases h : i.val < 146926
              case pos =>
                have hir : i = (146925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146925
              case neg =>
                have hir : i = (146926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146926
      case neg =>
        by_cases h : i.val < 146933
        case pos =>
          by_cases h : i.val < 146930
          case pos =>
            by_cases h : i.val < 146928
            case pos =>
              have hir : i = (146927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146927
            case neg =>
              by_cases h : i.val < 146929
              case pos =>
                have hir : i = (146928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146928
              case neg =>
                have hir : i = (146929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146929
          case neg =>
            by_cases h : i.val < 146931
            case pos =>
              have hir : i = (146930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146930
            case neg =>
              by_cases h : i.val < 146932
              case pos =>
                have hir : i = (146931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146931
              case neg =>
                have hir : i = (146932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146932
        case neg =>
          by_cases h : i.val < 146936
          case pos =>
            by_cases h : i.val < 146934
            case pos =>
              have hir : i = (146933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146933
            case neg =>
              by_cases h : i.val < 146935
              case pos =>
                have hir : i = (146934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146934
              case neg =>
                have hir : i = (146935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146935
          case neg =>
            by_cases h : i.val < 146938
            case pos =>
              by_cases h : i.val < 146937
              case pos =>
                have hir : i = (146936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146936
              case neg =>
                have hir : i = (146937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146937
            case neg =>
              by_cases h : i.val < 146939
              case pos =>
                have hir : i = (146938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146938
              case neg =>
                have hir : i = (146939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I132

/-- The complete scalar relation interval [146940,147040). -/
theorem I133 (i : Fin 149155) (hlo : 146940 ≤ i.val) (hhi : i.val < 147040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 146990
  case pos =>
    by_cases h : i.val < 146965
    case pos =>
      by_cases h : i.val < 146952
      case pos =>
        by_cases h : i.val < 146946
        case pos =>
          by_cases h : i.val < 146943
          case pos =>
            by_cases h : i.val < 146941
            case pos =>
              have hir : i = (146940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146940
            case neg =>
              by_cases h : i.val < 146942
              case pos =>
                have hir : i = (146941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146941
              case neg =>
                have hir : i = (146942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146942
          case neg =>
            by_cases h : i.val < 146944
            case pos =>
              have hir : i = (146943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146943
            case neg =>
              by_cases h : i.val < 146945
              case pos =>
                have hir : i = (146944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146944
              case neg =>
                have hir : i = (146945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146945
        case neg =>
          by_cases h : i.val < 146949
          case pos =>
            by_cases h : i.val < 146947
            case pos =>
              have hir : i = (146946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146946
            case neg =>
              by_cases h : i.val < 146948
              case pos =>
                have hir : i = (146947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146947
              case neg =>
                have hir : i = (146948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146948
          case neg =>
            by_cases h : i.val < 146950
            case pos =>
              have hir : i = (146949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146949
            case neg =>
              by_cases h : i.val < 146951
              case pos =>
                have hir : i = (146950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146950
              case neg =>
                have hir : i = (146951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146951
      case neg =>
        by_cases h : i.val < 146958
        case pos =>
          by_cases h : i.val < 146955
          case pos =>
            by_cases h : i.val < 146953
            case pos =>
              have hir : i = (146952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146952
            case neg =>
              by_cases h : i.val < 146954
              case pos =>
                have hir : i = (146953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146953
              case neg =>
                have hir : i = (146954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146954
          case neg =>
            by_cases h : i.val < 146956
            case pos =>
              have hir : i = (146955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146955
            case neg =>
              by_cases h : i.val < 146957
              case pos =>
                have hir : i = (146956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146956
              case neg =>
                have hir : i = (146957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146957
        case neg =>
          by_cases h : i.val < 146961
          case pos =>
            by_cases h : i.val < 146959
            case pos =>
              have hir : i = (146958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146958
            case neg =>
              by_cases h : i.val < 146960
              case pos =>
                have hir : i = (146959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146959
              case neg =>
                have hir : i = (146960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146960
          case neg =>
            by_cases h : i.val < 146963
            case pos =>
              by_cases h : i.val < 146962
              case pos =>
                have hir : i = (146961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146961
              case neg =>
                have hir : i = (146962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146962
            case neg =>
              by_cases h : i.val < 146964
              case pos =>
                have hir : i = (146963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146963
              case neg =>
                have hir : i = (146964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146964
    case neg =>
      by_cases h : i.val < 146977
      case pos =>
        by_cases h : i.val < 146971
        case pos =>
          by_cases h : i.val < 146968
          case pos =>
            by_cases h : i.val < 146966
            case pos =>
              have hir : i = (146965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146965
            case neg =>
              by_cases h : i.val < 146967
              case pos =>
                have hir : i = (146966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146966
              case neg =>
                have hir : i = (146967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146967
          case neg =>
            by_cases h : i.val < 146969
            case pos =>
              have hir : i = (146968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146968
            case neg =>
              by_cases h : i.val < 146970
              case pos =>
                have hir : i = (146969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146969
              case neg =>
                have hir : i = (146970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146970
        case neg =>
          by_cases h : i.val < 146974
          case pos =>
            by_cases h : i.val < 146972
            case pos =>
              have hir : i = (146971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146971
            case neg =>
              by_cases h : i.val < 146973
              case pos =>
                have hir : i = (146972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146972
              case neg =>
                have hir : i = (146973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146973
          case neg =>
            by_cases h : i.val < 146975
            case pos =>
              have hir : i = (146974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146974
            case neg =>
              by_cases h : i.val < 146976
              case pos =>
                have hir : i = (146975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146975
              case neg =>
                have hir : i = (146976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146976
      case neg =>
        by_cases h : i.val < 146983
        case pos =>
          by_cases h : i.val < 146980
          case pos =>
            by_cases h : i.val < 146978
            case pos =>
              have hir : i = (146977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146977
            case neg =>
              by_cases h : i.val < 146979
              case pos =>
                have hir : i = (146978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146978
              case neg =>
                have hir : i = (146979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146979
          case neg =>
            by_cases h : i.val < 146981
            case pos =>
              have hir : i = (146980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146980
            case neg =>
              by_cases h : i.val < 146982
              case pos =>
                have hir : i = (146981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146981
              case neg =>
                have hir : i = (146982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146982
        case neg =>
          by_cases h : i.val < 146986
          case pos =>
            by_cases h : i.val < 146984
            case pos =>
              have hir : i = (146983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146983
            case neg =>
              by_cases h : i.val < 146985
              case pos =>
                have hir : i = (146984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146984
              case neg =>
                have hir : i = (146985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146985
          case neg =>
            by_cases h : i.val < 146988
            case pos =>
              by_cases h : i.val < 146987
              case pos =>
                have hir : i = (146986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146986
              case neg =>
                have hir : i = (146987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146987
            case neg =>
              by_cases h : i.val < 146989
              case pos =>
                have hir : i = (146988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146988
              case neg =>
                have hir : i = (146989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146989
  case neg =>
    by_cases h : i.val < 147015
    case pos =>
      by_cases h : i.val < 147002
      case pos =>
        by_cases h : i.val < 146996
        case pos =>
          by_cases h : i.val < 146993
          case pos =>
            by_cases h : i.val < 146991
            case pos =>
              have hir : i = (146990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146990
            case neg =>
              by_cases h : i.val < 146992
              case pos =>
                have hir : i = (146991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146991
              case neg =>
                have hir : i = (146992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146992
          case neg =>
            by_cases h : i.val < 146994
            case pos =>
              have hir : i = (146993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146993
            case neg =>
              by_cases h : i.val < 146995
              case pos =>
                have hir : i = (146994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146994
              case neg =>
                have hir : i = (146995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146995
        case neg =>
          by_cases h : i.val < 146999
          case pos =>
            by_cases h : i.val < 146997
            case pos =>
              have hir : i = (146996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146996
            case neg =>
              by_cases h : i.val < 146998
              case pos =>
                have hir : i = (146997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146997
              case neg =>
                have hir : i = (146998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_146998
          case neg =>
            by_cases h : i.val < 147000
            case pos =>
              have hir : i = (146999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_146999
            case neg =>
              by_cases h : i.val < 147001
              case pos =>
                have hir : i = (147000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147000
              case neg =>
                have hir : i = (147001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147001
      case neg =>
        by_cases h : i.val < 147008
        case pos =>
          by_cases h : i.val < 147005
          case pos =>
            by_cases h : i.val < 147003
            case pos =>
              have hir : i = (147002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147002
            case neg =>
              by_cases h : i.val < 147004
              case pos =>
                have hir : i = (147003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147003
              case neg =>
                have hir : i = (147004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147004
          case neg =>
            by_cases h : i.val < 147006
            case pos =>
              have hir : i = (147005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147005
            case neg =>
              by_cases h : i.val < 147007
              case pos =>
                have hir : i = (147006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147006
              case neg =>
                have hir : i = (147007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147007
        case neg =>
          by_cases h : i.val < 147011
          case pos =>
            by_cases h : i.val < 147009
            case pos =>
              have hir : i = (147008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147008
            case neg =>
              by_cases h : i.val < 147010
              case pos =>
                have hir : i = (147009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147009
              case neg =>
                have hir : i = (147010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147010
          case neg =>
            by_cases h : i.val < 147013
            case pos =>
              by_cases h : i.val < 147012
              case pos =>
                have hir : i = (147011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147011
              case neg =>
                have hir : i = (147012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147012
            case neg =>
              by_cases h : i.val < 147014
              case pos =>
                have hir : i = (147013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147013
              case neg =>
                have hir : i = (147014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147014
    case neg =>
      by_cases h : i.val < 147027
      case pos =>
        by_cases h : i.val < 147021
        case pos =>
          by_cases h : i.val < 147018
          case pos =>
            by_cases h : i.val < 147016
            case pos =>
              have hir : i = (147015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147015
            case neg =>
              by_cases h : i.val < 147017
              case pos =>
                have hir : i = (147016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147016
              case neg =>
                have hir : i = (147017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147017
          case neg =>
            by_cases h : i.val < 147019
            case pos =>
              have hir : i = (147018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147018
            case neg =>
              by_cases h : i.val < 147020
              case pos =>
                have hir : i = (147019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147019
              case neg =>
                have hir : i = (147020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147020
        case neg =>
          by_cases h : i.val < 147024
          case pos =>
            by_cases h : i.val < 147022
            case pos =>
              have hir : i = (147021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147021
            case neg =>
              by_cases h : i.val < 147023
              case pos =>
                have hir : i = (147022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147022
              case neg =>
                have hir : i = (147023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147023
          case neg =>
            by_cases h : i.val < 147025
            case pos =>
              have hir : i = (147024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147024
            case neg =>
              by_cases h : i.val < 147026
              case pos =>
                have hir : i = (147025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147025
              case neg =>
                have hir : i = (147026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147026
      case neg =>
        by_cases h : i.val < 147033
        case pos =>
          by_cases h : i.val < 147030
          case pos =>
            by_cases h : i.val < 147028
            case pos =>
              have hir : i = (147027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147027
            case neg =>
              by_cases h : i.val < 147029
              case pos =>
                have hir : i = (147028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147028
              case neg =>
                have hir : i = (147029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147029
          case neg =>
            by_cases h : i.val < 147031
            case pos =>
              have hir : i = (147030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147030
            case neg =>
              by_cases h : i.val < 147032
              case pos =>
                have hir : i = (147031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147031
              case neg =>
                have hir : i = (147032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147032
        case neg =>
          by_cases h : i.val < 147036
          case pos =>
            by_cases h : i.val < 147034
            case pos =>
              have hir : i = (147033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147033
            case neg =>
              by_cases h : i.val < 147035
              case pos =>
                have hir : i = (147034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147034
              case neg =>
                have hir : i = (147035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147035
          case neg =>
            by_cases h : i.val < 147038
            case pos =>
              by_cases h : i.val < 147037
              case pos =>
                have hir : i = (147036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147036
              case neg =>
                have hir : i = (147037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147037
            case neg =>
              by_cases h : i.val < 147039
              case pos =>
                have hir : i = (147038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147038
              case neg =>
                have hir : i = (147039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I133

/-- The complete scalar relation interval [147040,147140). -/
theorem I134 (i : Fin 149155) (hlo : 147040 ≤ i.val) (hhi : i.val < 147140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 147090
  case pos =>
    by_cases h : i.val < 147065
    case pos =>
      by_cases h : i.val < 147052
      case pos =>
        by_cases h : i.val < 147046
        case pos =>
          by_cases h : i.val < 147043
          case pos =>
            by_cases h : i.val < 147041
            case pos =>
              have hir : i = (147040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147040
            case neg =>
              by_cases h : i.val < 147042
              case pos =>
                have hir : i = (147041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147041
              case neg =>
                have hir : i = (147042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147042
          case neg =>
            by_cases h : i.val < 147044
            case pos =>
              have hir : i = (147043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147043
            case neg =>
              by_cases h : i.val < 147045
              case pos =>
                have hir : i = (147044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147044
              case neg =>
                have hir : i = (147045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147045
        case neg =>
          by_cases h : i.val < 147049
          case pos =>
            by_cases h : i.val < 147047
            case pos =>
              have hir : i = (147046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147046
            case neg =>
              by_cases h : i.val < 147048
              case pos =>
                have hir : i = (147047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147047
              case neg =>
                have hir : i = (147048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147048
          case neg =>
            by_cases h : i.val < 147050
            case pos =>
              have hir : i = (147049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147049
            case neg =>
              by_cases h : i.val < 147051
              case pos =>
                have hir : i = (147050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147050
              case neg =>
                have hir : i = (147051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147051
      case neg =>
        by_cases h : i.val < 147058
        case pos =>
          by_cases h : i.val < 147055
          case pos =>
            by_cases h : i.val < 147053
            case pos =>
              have hir : i = (147052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147052
            case neg =>
              by_cases h : i.val < 147054
              case pos =>
                have hir : i = (147053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147053
              case neg =>
                have hir : i = (147054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147054
          case neg =>
            by_cases h : i.val < 147056
            case pos =>
              have hir : i = (147055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147055
            case neg =>
              by_cases h : i.val < 147057
              case pos =>
                have hir : i = (147056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147056
              case neg =>
                have hir : i = (147057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147057
        case neg =>
          by_cases h : i.val < 147061
          case pos =>
            by_cases h : i.val < 147059
            case pos =>
              have hir : i = (147058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147058
            case neg =>
              by_cases h : i.val < 147060
              case pos =>
                have hir : i = (147059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147059
              case neg =>
                have hir : i = (147060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147060
          case neg =>
            by_cases h : i.val < 147063
            case pos =>
              by_cases h : i.val < 147062
              case pos =>
                have hir : i = (147061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147061
              case neg =>
                have hir : i = (147062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147062
            case neg =>
              by_cases h : i.val < 147064
              case pos =>
                have hir : i = (147063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147063
              case neg =>
                have hir : i = (147064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147064
    case neg =>
      by_cases h : i.val < 147077
      case pos =>
        by_cases h : i.val < 147071
        case pos =>
          by_cases h : i.val < 147068
          case pos =>
            by_cases h : i.val < 147066
            case pos =>
              have hir : i = (147065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147065
            case neg =>
              by_cases h : i.val < 147067
              case pos =>
                have hir : i = (147066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147066
              case neg =>
                have hir : i = (147067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147067
          case neg =>
            by_cases h : i.val < 147069
            case pos =>
              have hir : i = (147068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147068
            case neg =>
              by_cases h : i.val < 147070
              case pos =>
                have hir : i = (147069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147069
              case neg =>
                have hir : i = (147070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147070
        case neg =>
          by_cases h : i.val < 147074
          case pos =>
            by_cases h : i.val < 147072
            case pos =>
              have hir : i = (147071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147071
            case neg =>
              by_cases h : i.val < 147073
              case pos =>
                have hir : i = (147072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147072
              case neg =>
                have hir : i = (147073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147073
          case neg =>
            by_cases h : i.val < 147075
            case pos =>
              have hir : i = (147074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147074
            case neg =>
              by_cases h : i.val < 147076
              case pos =>
                have hir : i = (147075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147075
              case neg =>
                have hir : i = (147076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147076
      case neg =>
        by_cases h : i.val < 147083
        case pos =>
          by_cases h : i.val < 147080
          case pos =>
            by_cases h : i.val < 147078
            case pos =>
              have hir : i = (147077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147077
            case neg =>
              by_cases h : i.val < 147079
              case pos =>
                have hir : i = (147078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147078
              case neg =>
                have hir : i = (147079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147079
          case neg =>
            by_cases h : i.val < 147081
            case pos =>
              have hir : i = (147080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147080
            case neg =>
              by_cases h : i.val < 147082
              case pos =>
                have hir : i = (147081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147081
              case neg =>
                have hir : i = (147082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147082
        case neg =>
          by_cases h : i.val < 147086
          case pos =>
            by_cases h : i.val < 147084
            case pos =>
              have hir : i = (147083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147083
            case neg =>
              by_cases h : i.val < 147085
              case pos =>
                have hir : i = (147084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147084
              case neg =>
                have hir : i = (147085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147085
          case neg =>
            by_cases h : i.val < 147088
            case pos =>
              by_cases h : i.val < 147087
              case pos =>
                have hir : i = (147086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147086
              case neg =>
                have hir : i = (147087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147087
            case neg =>
              by_cases h : i.val < 147089
              case pos =>
                have hir : i = (147088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147088
              case neg =>
                have hir : i = (147089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147089
  case neg =>
    by_cases h : i.val < 147115
    case pos =>
      by_cases h : i.val < 147102
      case pos =>
        by_cases h : i.val < 147096
        case pos =>
          by_cases h : i.val < 147093
          case pos =>
            by_cases h : i.val < 147091
            case pos =>
              have hir : i = (147090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147090
            case neg =>
              by_cases h : i.val < 147092
              case pos =>
                have hir : i = (147091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147091
              case neg =>
                have hir : i = (147092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147092
          case neg =>
            by_cases h : i.val < 147094
            case pos =>
              have hir : i = (147093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147093
            case neg =>
              by_cases h : i.val < 147095
              case pos =>
                have hir : i = (147094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147094
              case neg =>
                have hir : i = (147095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147095
        case neg =>
          by_cases h : i.val < 147099
          case pos =>
            by_cases h : i.val < 147097
            case pos =>
              have hir : i = (147096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147096
            case neg =>
              by_cases h : i.val < 147098
              case pos =>
                have hir : i = (147097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147097
              case neg =>
                have hir : i = (147098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147098
          case neg =>
            by_cases h : i.val < 147100
            case pos =>
              have hir : i = (147099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147099
            case neg =>
              by_cases h : i.val < 147101
              case pos =>
                have hir : i = (147100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147100
              case neg =>
                have hir : i = (147101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147101
      case neg =>
        by_cases h : i.val < 147108
        case pos =>
          by_cases h : i.val < 147105
          case pos =>
            by_cases h : i.val < 147103
            case pos =>
              have hir : i = (147102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147102
            case neg =>
              by_cases h : i.val < 147104
              case pos =>
                have hir : i = (147103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147103
              case neg =>
                have hir : i = (147104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147104
          case neg =>
            by_cases h : i.val < 147106
            case pos =>
              have hir : i = (147105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147105
            case neg =>
              by_cases h : i.val < 147107
              case pos =>
                have hir : i = (147106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147106
              case neg =>
                have hir : i = (147107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147107
        case neg =>
          by_cases h : i.val < 147111
          case pos =>
            by_cases h : i.val < 147109
            case pos =>
              have hir : i = (147108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147108
            case neg =>
              by_cases h : i.val < 147110
              case pos =>
                have hir : i = (147109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147109
              case neg =>
                have hir : i = (147110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147110
          case neg =>
            by_cases h : i.val < 147113
            case pos =>
              by_cases h : i.val < 147112
              case pos =>
                have hir : i = (147111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147111
              case neg =>
                have hir : i = (147112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147112
            case neg =>
              by_cases h : i.val < 147114
              case pos =>
                have hir : i = (147113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147113
              case neg =>
                have hir : i = (147114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147114
    case neg =>
      by_cases h : i.val < 147127
      case pos =>
        by_cases h : i.val < 147121
        case pos =>
          by_cases h : i.val < 147118
          case pos =>
            by_cases h : i.val < 147116
            case pos =>
              have hir : i = (147115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147115
            case neg =>
              by_cases h : i.val < 147117
              case pos =>
                have hir : i = (147116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147116
              case neg =>
                have hir : i = (147117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147117
          case neg =>
            by_cases h : i.val < 147119
            case pos =>
              have hir : i = (147118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147118
            case neg =>
              by_cases h : i.val < 147120
              case pos =>
                have hir : i = (147119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147119
              case neg =>
                have hir : i = (147120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147120
        case neg =>
          by_cases h : i.val < 147124
          case pos =>
            by_cases h : i.val < 147122
            case pos =>
              have hir : i = (147121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147121
            case neg =>
              by_cases h : i.val < 147123
              case pos =>
                have hir : i = (147122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147122
              case neg =>
                have hir : i = (147123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147123
          case neg =>
            by_cases h : i.val < 147125
            case pos =>
              have hir : i = (147124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147124
            case neg =>
              by_cases h : i.val < 147126
              case pos =>
                have hir : i = (147125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147125
              case neg =>
                have hir : i = (147126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147126
      case neg =>
        by_cases h : i.val < 147133
        case pos =>
          by_cases h : i.val < 147130
          case pos =>
            by_cases h : i.val < 147128
            case pos =>
              have hir : i = (147127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147127
            case neg =>
              by_cases h : i.val < 147129
              case pos =>
                have hir : i = (147128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147128
              case neg =>
                have hir : i = (147129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147129
          case neg =>
            by_cases h : i.val < 147131
            case pos =>
              have hir : i = (147130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147130
            case neg =>
              by_cases h : i.val < 147132
              case pos =>
                have hir : i = (147131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147131
              case neg =>
                have hir : i = (147132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147132
        case neg =>
          by_cases h : i.val < 147136
          case pos =>
            by_cases h : i.val < 147134
            case pos =>
              have hir : i = (147133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147133
            case neg =>
              by_cases h : i.val < 147135
              case pos =>
                have hir : i = (147134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147134
              case neg =>
                have hir : i = (147135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147135
          case neg =>
            by_cases h : i.val < 147138
            case pos =>
              by_cases h : i.val < 147137
              case pos =>
                have hir : i = (147136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147136
              case neg =>
                have hir : i = (147137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147137
            case neg =>
              by_cases h : i.val < 147139
              case pos =>
                have hir : i = (147138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147138
              case neg =>
                have hir : i = (147139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I134

/-- The complete scalar relation interval [147140,147240). -/
theorem I135 (i : Fin 149155) (hlo : 147140 ≤ i.val) (hhi : i.val < 147240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 147190
  case pos =>
    by_cases h : i.val < 147165
    case pos =>
      by_cases h : i.val < 147152
      case pos =>
        by_cases h : i.val < 147146
        case pos =>
          by_cases h : i.val < 147143
          case pos =>
            by_cases h : i.val < 147141
            case pos =>
              have hir : i = (147140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147140
            case neg =>
              by_cases h : i.val < 147142
              case pos =>
                have hir : i = (147141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147141
              case neg =>
                have hir : i = (147142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147142
          case neg =>
            by_cases h : i.val < 147144
            case pos =>
              have hir : i = (147143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147143
            case neg =>
              by_cases h : i.val < 147145
              case pos =>
                have hir : i = (147144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147144
              case neg =>
                have hir : i = (147145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147145
        case neg =>
          by_cases h : i.val < 147149
          case pos =>
            by_cases h : i.val < 147147
            case pos =>
              have hir : i = (147146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147146
            case neg =>
              by_cases h : i.val < 147148
              case pos =>
                have hir : i = (147147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147147
              case neg =>
                have hir : i = (147148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147148
          case neg =>
            by_cases h : i.val < 147150
            case pos =>
              have hir : i = (147149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147149
            case neg =>
              by_cases h : i.val < 147151
              case pos =>
                have hir : i = (147150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147150
              case neg =>
                have hir : i = (147151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147151
      case neg =>
        by_cases h : i.val < 147158
        case pos =>
          by_cases h : i.val < 147155
          case pos =>
            by_cases h : i.val < 147153
            case pos =>
              have hir : i = (147152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147152
            case neg =>
              by_cases h : i.val < 147154
              case pos =>
                have hir : i = (147153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147153
              case neg =>
                have hir : i = (147154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147154
          case neg =>
            by_cases h : i.val < 147156
            case pos =>
              have hir : i = (147155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147155
            case neg =>
              by_cases h : i.val < 147157
              case pos =>
                have hir : i = (147156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147156
              case neg =>
                have hir : i = (147157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147157
        case neg =>
          by_cases h : i.val < 147161
          case pos =>
            by_cases h : i.val < 147159
            case pos =>
              have hir : i = (147158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147158
            case neg =>
              by_cases h : i.val < 147160
              case pos =>
                have hir : i = (147159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147159
              case neg =>
                have hir : i = (147160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147160
          case neg =>
            by_cases h : i.val < 147163
            case pos =>
              by_cases h : i.val < 147162
              case pos =>
                have hir : i = (147161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147161
              case neg =>
                have hir : i = (147162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147162
            case neg =>
              by_cases h : i.val < 147164
              case pos =>
                have hir : i = (147163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147163
              case neg =>
                have hir : i = (147164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147164
    case neg =>
      by_cases h : i.val < 147177
      case pos =>
        by_cases h : i.val < 147171
        case pos =>
          by_cases h : i.val < 147168
          case pos =>
            by_cases h : i.val < 147166
            case pos =>
              have hir : i = (147165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147165
            case neg =>
              by_cases h : i.val < 147167
              case pos =>
                have hir : i = (147166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147166
              case neg =>
                have hir : i = (147167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147167
          case neg =>
            by_cases h : i.val < 147169
            case pos =>
              have hir : i = (147168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147168
            case neg =>
              by_cases h : i.val < 147170
              case pos =>
                have hir : i = (147169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147169
              case neg =>
                have hir : i = (147170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147170
        case neg =>
          by_cases h : i.val < 147174
          case pos =>
            by_cases h : i.val < 147172
            case pos =>
              have hir : i = (147171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147171
            case neg =>
              by_cases h : i.val < 147173
              case pos =>
                have hir : i = (147172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147172
              case neg =>
                have hir : i = (147173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147173
          case neg =>
            by_cases h : i.val < 147175
            case pos =>
              have hir : i = (147174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147174
            case neg =>
              by_cases h : i.val < 147176
              case pos =>
                have hir : i = (147175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147175
              case neg =>
                have hir : i = (147176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147176
      case neg =>
        by_cases h : i.val < 147183
        case pos =>
          by_cases h : i.val < 147180
          case pos =>
            by_cases h : i.val < 147178
            case pos =>
              have hir : i = (147177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147177
            case neg =>
              by_cases h : i.val < 147179
              case pos =>
                have hir : i = (147178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147178
              case neg =>
                have hir : i = (147179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147179
          case neg =>
            by_cases h : i.val < 147181
            case pos =>
              have hir : i = (147180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147180
            case neg =>
              by_cases h : i.val < 147182
              case pos =>
                have hir : i = (147181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147181
              case neg =>
                have hir : i = (147182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147182
        case neg =>
          by_cases h : i.val < 147186
          case pos =>
            by_cases h : i.val < 147184
            case pos =>
              have hir : i = (147183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147183
            case neg =>
              by_cases h : i.val < 147185
              case pos =>
                have hir : i = (147184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147184
              case neg =>
                have hir : i = (147185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147185
          case neg =>
            by_cases h : i.val < 147188
            case pos =>
              by_cases h : i.val < 147187
              case pos =>
                have hir : i = (147186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147186
              case neg =>
                have hir : i = (147187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147187
            case neg =>
              by_cases h : i.val < 147189
              case pos =>
                have hir : i = (147188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147188
              case neg =>
                have hir : i = (147189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147189
  case neg =>
    by_cases h : i.val < 147215
    case pos =>
      by_cases h : i.val < 147202
      case pos =>
        by_cases h : i.val < 147196
        case pos =>
          by_cases h : i.val < 147193
          case pos =>
            by_cases h : i.val < 147191
            case pos =>
              have hir : i = (147190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147190
            case neg =>
              by_cases h : i.val < 147192
              case pos =>
                have hir : i = (147191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147191
              case neg =>
                have hir : i = (147192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147192
          case neg =>
            by_cases h : i.val < 147194
            case pos =>
              have hir : i = (147193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147193
            case neg =>
              by_cases h : i.val < 147195
              case pos =>
                have hir : i = (147194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147194
              case neg =>
                have hir : i = (147195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147195
        case neg =>
          by_cases h : i.val < 147199
          case pos =>
            by_cases h : i.val < 147197
            case pos =>
              have hir : i = (147196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147196
            case neg =>
              by_cases h : i.val < 147198
              case pos =>
                have hir : i = (147197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147197
              case neg =>
                have hir : i = (147198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147198
          case neg =>
            by_cases h : i.val < 147200
            case pos =>
              have hir : i = (147199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147199
            case neg =>
              by_cases h : i.val < 147201
              case pos =>
                have hir : i = (147200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147200
              case neg =>
                have hir : i = (147201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147201
      case neg =>
        by_cases h : i.val < 147208
        case pos =>
          by_cases h : i.val < 147205
          case pos =>
            by_cases h : i.val < 147203
            case pos =>
              have hir : i = (147202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147202
            case neg =>
              by_cases h : i.val < 147204
              case pos =>
                have hir : i = (147203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147203
              case neg =>
                have hir : i = (147204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147204
          case neg =>
            by_cases h : i.val < 147206
            case pos =>
              have hir : i = (147205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147205
            case neg =>
              by_cases h : i.val < 147207
              case pos =>
                have hir : i = (147206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147206
              case neg =>
                have hir : i = (147207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147207
        case neg =>
          by_cases h : i.val < 147211
          case pos =>
            by_cases h : i.val < 147209
            case pos =>
              have hir : i = (147208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147208
            case neg =>
              by_cases h : i.val < 147210
              case pos =>
                have hir : i = (147209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147209
              case neg =>
                have hir : i = (147210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147210
          case neg =>
            by_cases h : i.val < 147213
            case pos =>
              by_cases h : i.val < 147212
              case pos =>
                have hir : i = (147211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147211
              case neg =>
                have hir : i = (147212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147212
            case neg =>
              by_cases h : i.val < 147214
              case pos =>
                have hir : i = (147213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147213
              case neg =>
                have hir : i = (147214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147214
    case neg =>
      by_cases h : i.val < 147227
      case pos =>
        by_cases h : i.val < 147221
        case pos =>
          by_cases h : i.val < 147218
          case pos =>
            by_cases h : i.val < 147216
            case pos =>
              have hir : i = (147215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147215
            case neg =>
              by_cases h : i.val < 147217
              case pos =>
                have hir : i = (147216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147216
              case neg =>
                have hir : i = (147217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147217
          case neg =>
            by_cases h : i.val < 147219
            case pos =>
              have hir : i = (147218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147218
            case neg =>
              by_cases h : i.val < 147220
              case pos =>
                have hir : i = (147219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147219
              case neg =>
                have hir : i = (147220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147220
        case neg =>
          by_cases h : i.val < 147224
          case pos =>
            by_cases h : i.val < 147222
            case pos =>
              have hir : i = (147221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147221
            case neg =>
              by_cases h : i.val < 147223
              case pos =>
                have hir : i = (147222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147222
              case neg =>
                have hir : i = (147223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147223
          case neg =>
            by_cases h : i.val < 147225
            case pos =>
              have hir : i = (147224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147224
            case neg =>
              by_cases h : i.val < 147226
              case pos =>
                have hir : i = (147225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147225
              case neg =>
                have hir : i = (147226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147226
      case neg =>
        by_cases h : i.val < 147233
        case pos =>
          by_cases h : i.val < 147230
          case pos =>
            by_cases h : i.val < 147228
            case pos =>
              have hir : i = (147227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147227
            case neg =>
              by_cases h : i.val < 147229
              case pos =>
                have hir : i = (147228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147228
              case neg =>
                have hir : i = (147229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147229
          case neg =>
            by_cases h : i.val < 147231
            case pos =>
              have hir : i = (147230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147230
            case neg =>
              by_cases h : i.val < 147232
              case pos =>
                have hir : i = (147231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147231
              case neg =>
                have hir : i = (147232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147232
        case neg =>
          by_cases h : i.val < 147236
          case pos =>
            by_cases h : i.val < 147234
            case pos =>
              have hir : i = (147233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147233
            case neg =>
              by_cases h : i.val < 147235
              case pos =>
                have hir : i = (147234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147234
              case neg =>
                have hir : i = (147235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147235
          case neg =>
            by_cases h : i.val < 147238
            case pos =>
              by_cases h : i.val < 147237
              case pos =>
                have hir : i = (147236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147236
              case neg =>
                have hir : i = (147237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147237
            case neg =>
              by_cases h : i.val < 147239
              case pos =>
                have hir : i = (147238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147238
              case neg =>
                have hir : i = (147239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I135

/-- The complete scalar relation interval [147240,147340). -/
theorem I136 (i : Fin 149155) (hlo : 147240 ≤ i.val) (hhi : i.val < 147340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 147290
  case pos =>
    by_cases h : i.val < 147265
    case pos =>
      by_cases h : i.val < 147252
      case pos =>
        by_cases h : i.val < 147246
        case pos =>
          by_cases h : i.val < 147243
          case pos =>
            by_cases h : i.val < 147241
            case pos =>
              have hir : i = (147240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147240
            case neg =>
              by_cases h : i.val < 147242
              case pos =>
                have hir : i = (147241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147241
              case neg =>
                have hir : i = (147242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147242
          case neg =>
            by_cases h : i.val < 147244
            case pos =>
              have hir : i = (147243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147243
            case neg =>
              by_cases h : i.val < 147245
              case pos =>
                have hir : i = (147244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147244
              case neg =>
                have hir : i = (147245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147245
        case neg =>
          by_cases h : i.val < 147249
          case pos =>
            by_cases h : i.val < 147247
            case pos =>
              have hir : i = (147246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147246
            case neg =>
              by_cases h : i.val < 147248
              case pos =>
                have hir : i = (147247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147247
              case neg =>
                have hir : i = (147248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147248
          case neg =>
            by_cases h : i.val < 147250
            case pos =>
              have hir : i = (147249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147249
            case neg =>
              by_cases h : i.val < 147251
              case pos =>
                have hir : i = (147250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147250
              case neg =>
                have hir : i = (147251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147251
      case neg =>
        by_cases h : i.val < 147258
        case pos =>
          by_cases h : i.val < 147255
          case pos =>
            by_cases h : i.val < 147253
            case pos =>
              have hir : i = (147252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147252
            case neg =>
              by_cases h : i.val < 147254
              case pos =>
                have hir : i = (147253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147253
              case neg =>
                have hir : i = (147254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147254
          case neg =>
            by_cases h : i.val < 147256
            case pos =>
              have hir : i = (147255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147255
            case neg =>
              by_cases h : i.val < 147257
              case pos =>
                have hir : i = (147256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147256
              case neg =>
                have hir : i = (147257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147257
        case neg =>
          by_cases h : i.val < 147261
          case pos =>
            by_cases h : i.val < 147259
            case pos =>
              have hir : i = (147258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147258
            case neg =>
              by_cases h : i.val < 147260
              case pos =>
                have hir : i = (147259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147259
              case neg =>
                have hir : i = (147260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147260
          case neg =>
            by_cases h : i.val < 147263
            case pos =>
              by_cases h : i.val < 147262
              case pos =>
                have hir : i = (147261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147261
              case neg =>
                have hir : i = (147262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147262
            case neg =>
              by_cases h : i.val < 147264
              case pos =>
                have hir : i = (147263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147263
              case neg =>
                have hir : i = (147264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147264
    case neg =>
      by_cases h : i.val < 147277
      case pos =>
        by_cases h : i.val < 147271
        case pos =>
          by_cases h : i.val < 147268
          case pos =>
            by_cases h : i.val < 147266
            case pos =>
              have hir : i = (147265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147265
            case neg =>
              by_cases h : i.val < 147267
              case pos =>
                have hir : i = (147266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147266
              case neg =>
                have hir : i = (147267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147267
          case neg =>
            by_cases h : i.val < 147269
            case pos =>
              have hir : i = (147268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147268
            case neg =>
              by_cases h : i.val < 147270
              case pos =>
                have hir : i = (147269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147269
              case neg =>
                have hir : i = (147270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147270
        case neg =>
          by_cases h : i.val < 147274
          case pos =>
            by_cases h : i.val < 147272
            case pos =>
              have hir : i = (147271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147271
            case neg =>
              by_cases h : i.val < 147273
              case pos =>
                have hir : i = (147272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147272
              case neg =>
                have hir : i = (147273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147273
          case neg =>
            by_cases h : i.val < 147275
            case pos =>
              have hir : i = (147274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147274
            case neg =>
              by_cases h : i.val < 147276
              case pos =>
                have hir : i = (147275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147275
              case neg =>
                have hir : i = (147276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147276
      case neg =>
        by_cases h : i.val < 147283
        case pos =>
          by_cases h : i.val < 147280
          case pos =>
            by_cases h : i.val < 147278
            case pos =>
              have hir : i = (147277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147277
            case neg =>
              by_cases h : i.val < 147279
              case pos =>
                have hir : i = (147278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147278
              case neg =>
                have hir : i = (147279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147279
          case neg =>
            by_cases h : i.val < 147281
            case pos =>
              have hir : i = (147280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147280
            case neg =>
              by_cases h : i.val < 147282
              case pos =>
                have hir : i = (147281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147281
              case neg =>
                have hir : i = (147282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147282
        case neg =>
          by_cases h : i.val < 147286
          case pos =>
            by_cases h : i.val < 147284
            case pos =>
              have hir : i = (147283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147283
            case neg =>
              by_cases h : i.val < 147285
              case pos =>
                have hir : i = (147284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147284
              case neg =>
                have hir : i = (147285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147285
          case neg =>
            by_cases h : i.val < 147288
            case pos =>
              by_cases h : i.val < 147287
              case pos =>
                have hir : i = (147286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147286
              case neg =>
                have hir : i = (147287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147287
            case neg =>
              by_cases h : i.val < 147289
              case pos =>
                have hir : i = (147288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147288
              case neg =>
                have hir : i = (147289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147289
  case neg =>
    by_cases h : i.val < 147315
    case pos =>
      by_cases h : i.val < 147302
      case pos =>
        by_cases h : i.val < 147296
        case pos =>
          by_cases h : i.val < 147293
          case pos =>
            by_cases h : i.val < 147291
            case pos =>
              have hir : i = (147290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147290
            case neg =>
              by_cases h : i.val < 147292
              case pos =>
                have hir : i = (147291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147291
              case neg =>
                have hir : i = (147292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147292
          case neg =>
            by_cases h : i.val < 147294
            case pos =>
              have hir : i = (147293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147293
            case neg =>
              by_cases h : i.val < 147295
              case pos =>
                have hir : i = (147294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147294
              case neg =>
                have hir : i = (147295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147295
        case neg =>
          by_cases h : i.val < 147299
          case pos =>
            by_cases h : i.val < 147297
            case pos =>
              have hir : i = (147296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147296
            case neg =>
              by_cases h : i.val < 147298
              case pos =>
                have hir : i = (147297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147297
              case neg =>
                have hir : i = (147298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147298
          case neg =>
            by_cases h : i.val < 147300
            case pos =>
              have hir : i = (147299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147299
            case neg =>
              by_cases h : i.val < 147301
              case pos =>
                have hir : i = (147300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147300
              case neg =>
                have hir : i = (147301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147301
      case neg =>
        by_cases h : i.val < 147308
        case pos =>
          by_cases h : i.val < 147305
          case pos =>
            by_cases h : i.val < 147303
            case pos =>
              have hir : i = (147302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147302
            case neg =>
              by_cases h : i.val < 147304
              case pos =>
                have hir : i = (147303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147303
              case neg =>
                have hir : i = (147304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147304
          case neg =>
            by_cases h : i.val < 147306
            case pos =>
              have hir : i = (147305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147305
            case neg =>
              by_cases h : i.val < 147307
              case pos =>
                have hir : i = (147306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147306
              case neg =>
                have hir : i = (147307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147307
        case neg =>
          by_cases h : i.val < 147311
          case pos =>
            by_cases h : i.val < 147309
            case pos =>
              have hir : i = (147308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147308
            case neg =>
              by_cases h : i.val < 147310
              case pos =>
                have hir : i = (147309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147309
              case neg =>
                have hir : i = (147310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147310
          case neg =>
            by_cases h : i.val < 147313
            case pos =>
              by_cases h : i.val < 147312
              case pos =>
                have hir : i = (147311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147311
              case neg =>
                have hir : i = (147312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147312
            case neg =>
              by_cases h : i.val < 147314
              case pos =>
                have hir : i = (147313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147313
              case neg =>
                have hir : i = (147314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147314
    case neg =>
      by_cases h : i.val < 147327
      case pos =>
        by_cases h : i.val < 147321
        case pos =>
          by_cases h : i.val < 147318
          case pos =>
            by_cases h : i.val < 147316
            case pos =>
              have hir : i = (147315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147315
            case neg =>
              by_cases h : i.val < 147317
              case pos =>
                have hir : i = (147316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147316
              case neg =>
                have hir : i = (147317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147317
          case neg =>
            by_cases h : i.val < 147319
            case pos =>
              have hir : i = (147318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147318
            case neg =>
              by_cases h : i.val < 147320
              case pos =>
                have hir : i = (147319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147319
              case neg =>
                have hir : i = (147320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147320
        case neg =>
          by_cases h : i.val < 147324
          case pos =>
            by_cases h : i.val < 147322
            case pos =>
              have hir : i = (147321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147321
            case neg =>
              by_cases h : i.val < 147323
              case pos =>
                have hir : i = (147322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147322
              case neg =>
                have hir : i = (147323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147323
          case neg =>
            by_cases h : i.val < 147325
            case pos =>
              have hir : i = (147324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147324
            case neg =>
              by_cases h : i.val < 147326
              case pos =>
                have hir : i = (147325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147325
              case neg =>
                have hir : i = (147326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147326
      case neg =>
        by_cases h : i.val < 147333
        case pos =>
          by_cases h : i.val < 147330
          case pos =>
            by_cases h : i.val < 147328
            case pos =>
              have hir : i = (147327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147327
            case neg =>
              by_cases h : i.val < 147329
              case pos =>
                have hir : i = (147328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147328
              case neg =>
                have hir : i = (147329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147329
          case neg =>
            by_cases h : i.val < 147331
            case pos =>
              have hir : i = (147330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147330
            case neg =>
              by_cases h : i.val < 147332
              case pos =>
                have hir : i = (147331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147331
              case neg =>
                have hir : i = (147332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147332
        case neg =>
          by_cases h : i.val < 147336
          case pos =>
            by_cases h : i.val < 147334
            case pos =>
              have hir : i = (147333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147333
            case neg =>
              by_cases h : i.val < 147335
              case pos =>
                have hir : i = (147334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147334
              case neg =>
                have hir : i = (147335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147335
          case neg =>
            by_cases h : i.val < 147338
            case pos =>
              by_cases h : i.val < 147337
              case pos =>
                have hir : i = (147336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147336
              case neg =>
                have hir : i = (147337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147337
            case neg =>
              by_cases h : i.val < 147339
              case pos =>
                have hir : i = (147338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147338
              case neg =>
                have hir : i = (147339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I136

/-- The complete scalar relation interval [147340,147440). -/
theorem I137 (i : Fin 149155) (hlo : 147340 ≤ i.val) (hhi : i.val < 147440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 147390
  case pos =>
    by_cases h : i.val < 147365
    case pos =>
      by_cases h : i.val < 147352
      case pos =>
        by_cases h : i.val < 147346
        case pos =>
          by_cases h : i.val < 147343
          case pos =>
            by_cases h : i.val < 147341
            case pos =>
              have hir : i = (147340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147340
            case neg =>
              by_cases h : i.val < 147342
              case pos =>
                have hir : i = (147341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147341
              case neg =>
                have hir : i = (147342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147342
          case neg =>
            by_cases h : i.val < 147344
            case pos =>
              have hir : i = (147343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147343
            case neg =>
              by_cases h : i.val < 147345
              case pos =>
                have hir : i = (147344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147344
              case neg =>
                have hir : i = (147345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147345
        case neg =>
          by_cases h : i.val < 147349
          case pos =>
            by_cases h : i.val < 147347
            case pos =>
              have hir : i = (147346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147346
            case neg =>
              by_cases h : i.val < 147348
              case pos =>
                have hir : i = (147347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147347
              case neg =>
                have hir : i = (147348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147348
          case neg =>
            by_cases h : i.val < 147350
            case pos =>
              have hir : i = (147349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147349
            case neg =>
              by_cases h : i.val < 147351
              case pos =>
                have hir : i = (147350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147350
              case neg =>
                have hir : i = (147351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147351
      case neg =>
        by_cases h : i.val < 147358
        case pos =>
          by_cases h : i.val < 147355
          case pos =>
            by_cases h : i.val < 147353
            case pos =>
              have hir : i = (147352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147352
            case neg =>
              by_cases h : i.val < 147354
              case pos =>
                have hir : i = (147353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147353
              case neg =>
                have hir : i = (147354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147354
          case neg =>
            by_cases h : i.val < 147356
            case pos =>
              have hir : i = (147355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147355
            case neg =>
              by_cases h : i.val < 147357
              case pos =>
                have hir : i = (147356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147356
              case neg =>
                have hir : i = (147357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147357
        case neg =>
          by_cases h : i.val < 147361
          case pos =>
            by_cases h : i.val < 147359
            case pos =>
              have hir : i = (147358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147358
            case neg =>
              by_cases h : i.val < 147360
              case pos =>
                have hir : i = (147359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147359
              case neg =>
                have hir : i = (147360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147360
          case neg =>
            by_cases h : i.val < 147363
            case pos =>
              by_cases h : i.val < 147362
              case pos =>
                have hir : i = (147361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147361
              case neg =>
                have hir : i = (147362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147362
            case neg =>
              by_cases h : i.val < 147364
              case pos =>
                have hir : i = (147363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147363
              case neg =>
                have hir : i = (147364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147364
    case neg =>
      by_cases h : i.val < 147377
      case pos =>
        by_cases h : i.val < 147371
        case pos =>
          by_cases h : i.val < 147368
          case pos =>
            by_cases h : i.val < 147366
            case pos =>
              have hir : i = (147365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147365
            case neg =>
              by_cases h : i.val < 147367
              case pos =>
                have hir : i = (147366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147366
              case neg =>
                have hir : i = (147367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147367
          case neg =>
            by_cases h : i.val < 147369
            case pos =>
              have hir : i = (147368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147368
            case neg =>
              by_cases h : i.val < 147370
              case pos =>
                have hir : i = (147369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147369
              case neg =>
                have hir : i = (147370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147370
        case neg =>
          by_cases h : i.val < 147374
          case pos =>
            by_cases h : i.val < 147372
            case pos =>
              have hir : i = (147371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147371
            case neg =>
              by_cases h : i.val < 147373
              case pos =>
                have hir : i = (147372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147372
              case neg =>
                have hir : i = (147373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147373
          case neg =>
            by_cases h : i.val < 147375
            case pos =>
              have hir : i = (147374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147374
            case neg =>
              by_cases h : i.val < 147376
              case pos =>
                have hir : i = (147375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147375
              case neg =>
                have hir : i = (147376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147376
      case neg =>
        by_cases h : i.val < 147383
        case pos =>
          by_cases h : i.val < 147380
          case pos =>
            by_cases h : i.val < 147378
            case pos =>
              have hir : i = (147377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147377
            case neg =>
              by_cases h : i.val < 147379
              case pos =>
                have hir : i = (147378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147378
              case neg =>
                have hir : i = (147379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147379
          case neg =>
            by_cases h : i.val < 147381
            case pos =>
              have hir : i = (147380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147380
            case neg =>
              by_cases h : i.val < 147382
              case pos =>
                have hir : i = (147381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147381
              case neg =>
                have hir : i = (147382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147382
        case neg =>
          by_cases h : i.val < 147386
          case pos =>
            by_cases h : i.val < 147384
            case pos =>
              have hir : i = (147383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147383
            case neg =>
              by_cases h : i.val < 147385
              case pos =>
                have hir : i = (147384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147384
              case neg =>
                have hir : i = (147385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147385
          case neg =>
            by_cases h : i.val < 147388
            case pos =>
              by_cases h : i.val < 147387
              case pos =>
                have hir : i = (147386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147386
              case neg =>
                have hir : i = (147387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147387
            case neg =>
              by_cases h : i.val < 147389
              case pos =>
                have hir : i = (147388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147388
              case neg =>
                have hir : i = (147389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147389
  case neg =>
    by_cases h : i.val < 147415
    case pos =>
      by_cases h : i.val < 147402
      case pos =>
        by_cases h : i.val < 147396
        case pos =>
          by_cases h : i.val < 147393
          case pos =>
            by_cases h : i.val < 147391
            case pos =>
              have hir : i = (147390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147390
            case neg =>
              by_cases h : i.val < 147392
              case pos =>
                have hir : i = (147391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147391
              case neg =>
                have hir : i = (147392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147392
          case neg =>
            by_cases h : i.val < 147394
            case pos =>
              have hir : i = (147393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147393
            case neg =>
              by_cases h : i.val < 147395
              case pos =>
                have hir : i = (147394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147394
              case neg =>
                have hir : i = (147395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147395
        case neg =>
          by_cases h : i.val < 147399
          case pos =>
            by_cases h : i.val < 147397
            case pos =>
              have hir : i = (147396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147396
            case neg =>
              by_cases h : i.val < 147398
              case pos =>
                have hir : i = (147397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147397
              case neg =>
                have hir : i = (147398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147398
          case neg =>
            by_cases h : i.val < 147400
            case pos =>
              have hir : i = (147399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147399
            case neg =>
              by_cases h : i.val < 147401
              case pos =>
                have hir : i = (147400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147400
              case neg =>
                have hir : i = (147401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147401
      case neg =>
        by_cases h : i.val < 147408
        case pos =>
          by_cases h : i.val < 147405
          case pos =>
            by_cases h : i.val < 147403
            case pos =>
              have hir : i = (147402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147402
            case neg =>
              by_cases h : i.val < 147404
              case pos =>
                have hir : i = (147403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147403
              case neg =>
                have hir : i = (147404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147404
          case neg =>
            by_cases h : i.val < 147406
            case pos =>
              have hir : i = (147405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147405
            case neg =>
              by_cases h : i.val < 147407
              case pos =>
                have hir : i = (147406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147406
              case neg =>
                have hir : i = (147407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147407
        case neg =>
          by_cases h : i.val < 147411
          case pos =>
            by_cases h : i.val < 147409
            case pos =>
              have hir : i = (147408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147408
            case neg =>
              by_cases h : i.val < 147410
              case pos =>
                have hir : i = (147409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147409
              case neg =>
                have hir : i = (147410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147410
          case neg =>
            by_cases h : i.val < 147413
            case pos =>
              by_cases h : i.val < 147412
              case pos =>
                have hir : i = (147411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147411
              case neg =>
                have hir : i = (147412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147412
            case neg =>
              by_cases h : i.val < 147414
              case pos =>
                have hir : i = (147413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147413
              case neg =>
                have hir : i = (147414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147414
    case neg =>
      by_cases h : i.val < 147427
      case pos =>
        by_cases h : i.val < 147421
        case pos =>
          by_cases h : i.val < 147418
          case pos =>
            by_cases h : i.val < 147416
            case pos =>
              have hir : i = (147415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147415
            case neg =>
              by_cases h : i.val < 147417
              case pos =>
                have hir : i = (147416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147416
              case neg =>
                have hir : i = (147417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147417
          case neg =>
            by_cases h : i.val < 147419
            case pos =>
              have hir : i = (147418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147418
            case neg =>
              by_cases h : i.val < 147420
              case pos =>
                have hir : i = (147419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147419
              case neg =>
                have hir : i = (147420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147420
        case neg =>
          by_cases h : i.val < 147424
          case pos =>
            by_cases h : i.val < 147422
            case pos =>
              have hir : i = (147421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147421
            case neg =>
              by_cases h : i.val < 147423
              case pos =>
                have hir : i = (147422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147422
              case neg =>
                have hir : i = (147423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147423
          case neg =>
            by_cases h : i.val < 147425
            case pos =>
              have hir : i = (147424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147424
            case neg =>
              by_cases h : i.val < 147426
              case pos =>
                have hir : i = (147425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147425
              case neg =>
                have hir : i = (147426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147426
      case neg =>
        by_cases h : i.val < 147433
        case pos =>
          by_cases h : i.val < 147430
          case pos =>
            by_cases h : i.val < 147428
            case pos =>
              have hir : i = (147427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147427
            case neg =>
              by_cases h : i.val < 147429
              case pos =>
                have hir : i = (147428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147428
              case neg =>
                have hir : i = (147429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147429
          case neg =>
            by_cases h : i.val < 147431
            case pos =>
              have hir : i = (147430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147430
            case neg =>
              by_cases h : i.val < 147432
              case pos =>
                have hir : i = (147431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147431
              case neg =>
                have hir : i = (147432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147432
        case neg =>
          by_cases h : i.val < 147436
          case pos =>
            by_cases h : i.val < 147434
            case pos =>
              have hir : i = (147433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147433
            case neg =>
              by_cases h : i.val < 147435
              case pos =>
                have hir : i = (147434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147434
              case neg =>
                have hir : i = (147435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147435
          case neg =>
            by_cases h : i.val < 147438
            case pos =>
              by_cases h : i.val < 147437
              case pos =>
                have hir : i = (147436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147436
              case neg =>
                have hir : i = (147437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147437
            case neg =>
              by_cases h : i.val < 147439
              case pos =>
                have hir : i = (147438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147438
              case neg =>
                have hir : i = (147439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I137

/-- The complete scalar relation interval [147440,147540). -/
theorem I138 (i : Fin 149155) (hlo : 147440 ≤ i.val) (hhi : i.val < 147540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 147490
  case pos =>
    by_cases h : i.val < 147465
    case pos =>
      by_cases h : i.val < 147452
      case pos =>
        by_cases h : i.val < 147446
        case pos =>
          by_cases h : i.val < 147443
          case pos =>
            by_cases h : i.val < 147441
            case pos =>
              have hir : i = (147440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147440
            case neg =>
              by_cases h : i.val < 147442
              case pos =>
                have hir : i = (147441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147441
              case neg =>
                have hir : i = (147442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147442
          case neg =>
            by_cases h : i.val < 147444
            case pos =>
              have hir : i = (147443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147443
            case neg =>
              by_cases h : i.val < 147445
              case pos =>
                have hir : i = (147444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147444
              case neg =>
                have hir : i = (147445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147445
        case neg =>
          by_cases h : i.val < 147449
          case pos =>
            by_cases h : i.val < 147447
            case pos =>
              have hir : i = (147446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147446
            case neg =>
              by_cases h : i.val < 147448
              case pos =>
                have hir : i = (147447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147447
              case neg =>
                have hir : i = (147448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147448
          case neg =>
            by_cases h : i.val < 147450
            case pos =>
              have hir : i = (147449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147449
            case neg =>
              by_cases h : i.val < 147451
              case pos =>
                have hir : i = (147450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147450
              case neg =>
                have hir : i = (147451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147451
      case neg =>
        by_cases h : i.val < 147458
        case pos =>
          by_cases h : i.val < 147455
          case pos =>
            by_cases h : i.val < 147453
            case pos =>
              have hir : i = (147452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147452
            case neg =>
              by_cases h : i.val < 147454
              case pos =>
                have hir : i = (147453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147453
              case neg =>
                have hir : i = (147454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147454
          case neg =>
            by_cases h : i.val < 147456
            case pos =>
              have hir : i = (147455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147455
            case neg =>
              by_cases h : i.val < 147457
              case pos =>
                have hir : i = (147456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147456
              case neg =>
                have hir : i = (147457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147457
        case neg =>
          by_cases h : i.val < 147461
          case pos =>
            by_cases h : i.val < 147459
            case pos =>
              have hir : i = (147458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147458
            case neg =>
              by_cases h : i.val < 147460
              case pos =>
                have hir : i = (147459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147459
              case neg =>
                have hir : i = (147460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147460
          case neg =>
            by_cases h : i.val < 147463
            case pos =>
              by_cases h : i.val < 147462
              case pos =>
                have hir : i = (147461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147461
              case neg =>
                have hir : i = (147462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147462
            case neg =>
              by_cases h : i.val < 147464
              case pos =>
                have hir : i = (147463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147463
              case neg =>
                have hir : i = (147464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147464
    case neg =>
      by_cases h : i.val < 147477
      case pos =>
        by_cases h : i.val < 147471
        case pos =>
          by_cases h : i.val < 147468
          case pos =>
            by_cases h : i.val < 147466
            case pos =>
              have hir : i = (147465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147465
            case neg =>
              by_cases h : i.val < 147467
              case pos =>
                have hir : i = (147466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147466
              case neg =>
                have hir : i = (147467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147467
          case neg =>
            by_cases h : i.val < 147469
            case pos =>
              have hir : i = (147468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147468
            case neg =>
              by_cases h : i.val < 147470
              case pos =>
                have hir : i = (147469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147469
              case neg =>
                have hir : i = (147470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147470
        case neg =>
          by_cases h : i.val < 147474
          case pos =>
            by_cases h : i.val < 147472
            case pos =>
              have hir : i = (147471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147471
            case neg =>
              by_cases h : i.val < 147473
              case pos =>
                have hir : i = (147472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147472
              case neg =>
                have hir : i = (147473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147473
          case neg =>
            by_cases h : i.val < 147475
            case pos =>
              have hir : i = (147474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147474
            case neg =>
              by_cases h : i.val < 147476
              case pos =>
                have hir : i = (147475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147475
              case neg =>
                have hir : i = (147476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147476
      case neg =>
        by_cases h : i.val < 147483
        case pos =>
          by_cases h : i.val < 147480
          case pos =>
            by_cases h : i.val < 147478
            case pos =>
              have hir : i = (147477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147477
            case neg =>
              by_cases h : i.val < 147479
              case pos =>
                have hir : i = (147478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147478
              case neg =>
                have hir : i = (147479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147479
          case neg =>
            by_cases h : i.val < 147481
            case pos =>
              have hir : i = (147480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147480
            case neg =>
              by_cases h : i.val < 147482
              case pos =>
                have hir : i = (147481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147481
              case neg =>
                have hir : i = (147482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147482
        case neg =>
          by_cases h : i.val < 147486
          case pos =>
            by_cases h : i.val < 147484
            case pos =>
              have hir : i = (147483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147483
            case neg =>
              by_cases h : i.val < 147485
              case pos =>
                have hir : i = (147484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147484
              case neg =>
                have hir : i = (147485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147485
          case neg =>
            by_cases h : i.val < 147488
            case pos =>
              by_cases h : i.val < 147487
              case pos =>
                have hir : i = (147486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147486
              case neg =>
                have hir : i = (147487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147487
            case neg =>
              by_cases h : i.val < 147489
              case pos =>
                have hir : i = (147488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147488
              case neg =>
                have hir : i = (147489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147489
  case neg =>
    by_cases h : i.val < 147515
    case pos =>
      by_cases h : i.val < 147502
      case pos =>
        by_cases h : i.val < 147496
        case pos =>
          by_cases h : i.val < 147493
          case pos =>
            by_cases h : i.val < 147491
            case pos =>
              have hir : i = (147490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147490
            case neg =>
              by_cases h : i.val < 147492
              case pos =>
                have hir : i = (147491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147491
              case neg =>
                have hir : i = (147492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147492
          case neg =>
            by_cases h : i.val < 147494
            case pos =>
              have hir : i = (147493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147493
            case neg =>
              by_cases h : i.val < 147495
              case pos =>
                have hir : i = (147494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147494
              case neg =>
                have hir : i = (147495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147495
        case neg =>
          by_cases h : i.val < 147499
          case pos =>
            by_cases h : i.val < 147497
            case pos =>
              have hir : i = (147496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147496
            case neg =>
              by_cases h : i.val < 147498
              case pos =>
                have hir : i = (147497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147497
              case neg =>
                have hir : i = (147498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147498
          case neg =>
            by_cases h : i.val < 147500
            case pos =>
              have hir : i = (147499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147499
            case neg =>
              by_cases h : i.val < 147501
              case pos =>
                have hir : i = (147500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147500
              case neg =>
                have hir : i = (147501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147501
      case neg =>
        by_cases h : i.val < 147508
        case pos =>
          by_cases h : i.val < 147505
          case pos =>
            by_cases h : i.val < 147503
            case pos =>
              have hir : i = (147502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147502
            case neg =>
              by_cases h : i.val < 147504
              case pos =>
                have hir : i = (147503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147503
              case neg =>
                have hir : i = (147504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147504
          case neg =>
            by_cases h : i.val < 147506
            case pos =>
              have hir : i = (147505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147505
            case neg =>
              by_cases h : i.val < 147507
              case pos =>
                have hir : i = (147506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147506
              case neg =>
                have hir : i = (147507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147507
        case neg =>
          by_cases h : i.val < 147511
          case pos =>
            by_cases h : i.val < 147509
            case pos =>
              have hir : i = (147508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147508
            case neg =>
              by_cases h : i.val < 147510
              case pos =>
                have hir : i = (147509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147509
              case neg =>
                have hir : i = (147510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147510
          case neg =>
            by_cases h : i.val < 147513
            case pos =>
              by_cases h : i.val < 147512
              case pos =>
                have hir : i = (147511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147511
              case neg =>
                have hir : i = (147512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147512
            case neg =>
              by_cases h : i.val < 147514
              case pos =>
                have hir : i = (147513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147513
              case neg =>
                have hir : i = (147514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147514
    case neg =>
      by_cases h : i.val < 147527
      case pos =>
        by_cases h : i.val < 147521
        case pos =>
          by_cases h : i.val < 147518
          case pos =>
            by_cases h : i.val < 147516
            case pos =>
              have hir : i = (147515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147515
            case neg =>
              by_cases h : i.val < 147517
              case pos =>
                have hir : i = (147516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147516
              case neg =>
                have hir : i = (147517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147517
          case neg =>
            by_cases h : i.val < 147519
            case pos =>
              have hir : i = (147518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147518
            case neg =>
              by_cases h : i.val < 147520
              case pos =>
                have hir : i = (147519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147519
              case neg =>
                have hir : i = (147520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147520
        case neg =>
          by_cases h : i.val < 147524
          case pos =>
            by_cases h : i.val < 147522
            case pos =>
              have hir : i = (147521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147521
            case neg =>
              by_cases h : i.val < 147523
              case pos =>
                have hir : i = (147522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147522
              case neg =>
                have hir : i = (147523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147523
          case neg =>
            by_cases h : i.val < 147525
            case pos =>
              have hir : i = (147524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147524
            case neg =>
              by_cases h : i.val < 147526
              case pos =>
                have hir : i = (147525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147525
              case neg =>
                have hir : i = (147526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147526
      case neg =>
        by_cases h : i.val < 147533
        case pos =>
          by_cases h : i.val < 147530
          case pos =>
            by_cases h : i.val < 147528
            case pos =>
              have hir : i = (147527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147527
            case neg =>
              by_cases h : i.val < 147529
              case pos =>
                have hir : i = (147528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147528
              case neg =>
                have hir : i = (147529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147529
          case neg =>
            by_cases h : i.val < 147531
            case pos =>
              have hir : i = (147530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147530
            case neg =>
              by_cases h : i.val < 147532
              case pos =>
                have hir : i = (147531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147531
              case neg =>
                have hir : i = (147532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147532
        case neg =>
          by_cases h : i.val < 147536
          case pos =>
            by_cases h : i.val < 147534
            case pos =>
              have hir : i = (147533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147533
            case neg =>
              by_cases h : i.val < 147535
              case pos =>
                have hir : i = (147534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147534
              case neg =>
                have hir : i = (147535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147535
          case neg =>
            by_cases h : i.val < 147538
            case pos =>
              by_cases h : i.val < 147537
              case pos =>
                have hir : i = (147536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147536
              case neg =>
                have hir : i = (147537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147537
            case neg =>
              by_cases h : i.val < 147539
              case pos =>
                have hir : i = (147538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147538
              case neg =>
                have hir : i = (147539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I138

/-- The complete scalar relation interval [147540,147640). -/
theorem I139 (i : Fin 149155) (hlo : 147540 ≤ i.val) (hhi : i.val < 147640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 147590
  case pos =>
    by_cases h : i.val < 147565
    case pos =>
      by_cases h : i.val < 147552
      case pos =>
        by_cases h : i.val < 147546
        case pos =>
          by_cases h : i.val < 147543
          case pos =>
            by_cases h : i.val < 147541
            case pos =>
              have hir : i = (147540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147540
            case neg =>
              by_cases h : i.val < 147542
              case pos =>
                have hir : i = (147541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147541
              case neg =>
                have hir : i = (147542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147542
          case neg =>
            by_cases h : i.val < 147544
            case pos =>
              have hir : i = (147543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147543
            case neg =>
              by_cases h : i.val < 147545
              case pos =>
                have hir : i = (147544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147544
              case neg =>
                have hir : i = (147545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147545
        case neg =>
          by_cases h : i.val < 147549
          case pos =>
            by_cases h : i.val < 147547
            case pos =>
              have hir : i = (147546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147546
            case neg =>
              by_cases h : i.val < 147548
              case pos =>
                have hir : i = (147547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147547
              case neg =>
                have hir : i = (147548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147548
          case neg =>
            by_cases h : i.val < 147550
            case pos =>
              have hir : i = (147549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147549
            case neg =>
              by_cases h : i.val < 147551
              case pos =>
                have hir : i = (147550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147550
              case neg =>
                have hir : i = (147551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147551
      case neg =>
        by_cases h : i.val < 147558
        case pos =>
          by_cases h : i.val < 147555
          case pos =>
            by_cases h : i.val < 147553
            case pos =>
              have hir : i = (147552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147552
            case neg =>
              by_cases h : i.val < 147554
              case pos =>
                have hir : i = (147553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147553
              case neg =>
                have hir : i = (147554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147554
          case neg =>
            by_cases h : i.val < 147556
            case pos =>
              have hir : i = (147555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147555
            case neg =>
              by_cases h : i.val < 147557
              case pos =>
                have hir : i = (147556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147556
              case neg =>
                have hir : i = (147557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147557
        case neg =>
          by_cases h : i.val < 147561
          case pos =>
            by_cases h : i.val < 147559
            case pos =>
              have hir : i = (147558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147558
            case neg =>
              by_cases h : i.val < 147560
              case pos =>
                have hir : i = (147559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147559
              case neg =>
                have hir : i = (147560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147560
          case neg =>
            by_cases h : i.val < 147563
            case pos =>
              by_cases h : i.val < 147562
              case pos =>
                have hir : i = (147561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147561
              case neg =>
                have hir : i = (147562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147562
            case neg =>
              by_cases h : i.val < 147564
              case pos =>
                have hir : i = (147563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147563
              case neg =>
                have hir : i = (147564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147564
    case neg =>
      by_cases h : i.val < 147577
      case pos =>
        by_cases h : i.val < 147571
        case pos =>
          by_cases h : i.val < 147568
          case pos =>
            by_cases h : i.val < 147566
            case pos =>
              have hir : i = (147565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147565
            case neg =>
              by_cases h : i.val < 147567
              case pos =>
                have hir : i = (147566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147566
              case neg =>
                have hir : i = (147567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147567
          case neg =>
            by_cases h : i.val < 147569
            case pos =>
              have hir : i = (147568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147568
            case neg =>
              by_cases h : i.val < 147570
              case pos =>
                have hir : i = (147569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147569
              case neg =>
                have hir : i = (147570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147570
        case neg =>
          by_cases h : i.val < 147574
          case pos =>
            by_cases h : i.val < 147572
            case pos =>
              have hir : i = (147571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147571
            case neg =>
              by_cases h : i.val < 147573
              case pos =>
                have hir : i = (147572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147572
              case neg =>
                have hir : i = (147573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147573
          case neg =>
            by_cases h : i.val < 147575
            case pos =>
              have hir : i = (147574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147574
            case neg =>
              by_cases h : i.val < 147576
              case pos =>
                have hir : i = (147575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147575
              case neg =>
                have hir : i = (147576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147576
      case neg =>
        by_cases h : i.val < 147583
        case pos =>
          by_cases h : i.val < 147580
          case pos =>
            by_cases h : i.val < 147578
            case pos =>
              have hir : i = (147577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147577
            case neg =>
              by_cases h : i.val < 147579
              case pos =>
                have hir : i = (147578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147578
              case neg =>
                have hir : i = (147579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147579
          case neg =>
            by_cases h : i.val < 147581
            case pos =>
              have hir : i = (147580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147580
            case neg =>
              by_cases h : i.val < 147582
              case pos =>
                have hir : i = (147581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147581
              case neg =>
                have hir : i = (147582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147582
        case neg =>
          by_cases h : i.val < 147586
          case pos =>
            by_cases h : i.val < 147584
            case pos =>
              have hir : i = (147583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147583
            case neg =>
              by_cases h : i.val < 147585
              case pos =>
                have hir : i = (147584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147584
              case neg =>
                have hir : i = (147585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147585
          case neg =>
            by_cases h : i.val < 147588
            case pos =>
              by_cases h : i.val < 147587
              case pos =>
                have hir : i = (147586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147586
              case neg =>
                have hir : i = (147587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147587
            case neg =>
              by_cases h : i.val < 147589
              case pos =>
                have hir : i = (147588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147588
              case neg =>
                have hir : i = (147589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147589
  case neg =>
    by_cases h : i.val < 147615
    case pos =>
      by_cases h : i.val < 147602
      case pos =>
        by_cases h : i.val < 147596
        case pos =>
          by_cases h : i.val < 147593
          case pos =>
            by_cases h : i.val < 147591
            case pos =>
              have hir : i = (147590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147590
            case neg =>
              by_cases h : i.val < 147592
              case pos =>
                have hir : i = (147591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147591
              case neg =>
                have hir : i = (147592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147592
          case neg =>
            by_cases h : i.val < 147594
            case pos =>
              have hir : i = (147593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147593
            case neg =>
              by_cases h : i.val < 147595
              case pos =>
                have hir : i = (147594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147594
              case neg =>
                have hir : i = (147595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147595
        case neg =>
          by_cases h : i.val < 147599
          case pos =>
            by_cases h : i.val < 147597
            case pos =>
              have hir : i = (147596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147596
            case neg =>
              by_cases h : i.val < 147598
              case pos =>
                have hir : i = (147597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147597
              case neg =>
                have hir : i = (147598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147598
          case neg =>
            by_cases h : i.val < 147600
            case pos =>
              have hir : i = (147599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147599
            case neg =>
              by_cases h : i.val < 147601
              case pos =>
                have hir : i = (147600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147600
              case neg =>
                have hir : i = (147601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147601
      case neg =>
        by_cases h : i.val < 147608
        case pos =>
          by_cases h : i.val < 147605
          case pos =>
            by_cases h : i.val < 147603
            case pos =>
              have hir : i = (147602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147602
            case neg =>
              by_cases h : i.val < 147604
              case pos =>
                have hir : i = (147603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147603
              case neg =>
                have hir : i = (147604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147604
          case neg =>
            by_cases h : i.val < 147606
            case pos =>
              have hir : i = (147605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147605
            case neg =>
              by_cases h : i.val < 147607
              case pos =>
                have hir : i = (147606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147606
              case neg =>
                have hir : i = (147607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147607
        case neg =>
          by_cases h : i.val < 147611
          case pos =>
            by_cases h : i.val < 147609
            case pos =>
              have hir : i = (147608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147608
            case neg =>
              by_cases h : i.val < 147610
              case pos =>
                have hir : i = (147609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147609
              case neg =>
                have hir : i = (147610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147610
          case neg =>
            by_cases h : i.val < 147613
            case pos =>
              by_cases h : i.val < 147612
              case pos =>
                have hir : i = (147611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147611
              case neg =>
                have hir : i = (147612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147612
            case neg =>
              by_cases h : i.val < 147614
              case pos =>
                have hir : i = (147613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147613
              case neg =>
                have hir : i = (147614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147614
    case neg =>
      by_cases h : i.val < 147627
      case pos =>
        by_cases h : i.val < 147621
        case pos =>
          by_cases h : i.val < 147618
          case pos =>
            by_cases h : i.val < 147616
            case pos =>
              have hir : i = (147615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147615
            case neg =>
              by_cases h : i.val < 147617
              case pos =>
                have hir : i = (147616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147616
              case neg =>
                have hir : i = (147617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147617
          case neg =>
            by_cases h : i.val < 147619
            case pos =>
              have hir : i = (147618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147618
            case neg =>
              by_cases h : i.val < 147620
              case pos =>
                have hir : i = (147619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147619
              case neg =>
                have hir : i = (147620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147620
        case neg =>
          by_cases h : i.val < 147624
          case pos =>
            by_cases h : i.val < 147622
            case pos =>
              have hir : i = (147621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147621
            case neg =>
              by_cases h : i.val < 147623
              case pos =>
                have hir : i = (147622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147622
              case neg =>
                have hir : i = (147623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147623
          case neg =>
            by_cases h : i.val < 147625
            case pos =>
              have hir : i = (147624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147624
            case neg =>
              by_cases h : i.val < 147626
              case pos =>
                have hir : i = (147625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147625
              case neg =>
                have hir : i = (147626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147626
      case neg =>
        by_cases h : i.val < 147633
        case pos =>
          by_cases h : i.val < 147630
          case pos =>
            by_cases h : i.val < 147628
            case pos =>
              have hir : i = (147627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147627
            case neg =>
              by_cases h : i.val < 147629
              case pos =>
                have hir : i = (147628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147628
              case neg =>
                have hir : i = (147629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147629
          case neg =>
            by_cases h : i.val < 147631
            case pos =>
              have hir : i = (147630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147630
            case neg =>
              by_cases h : i.val < 147632
              case pos =>
                have hir : i = (147631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147631
              case neg =>
                have hir : i = (147632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147632
        case neg =>
          by_cases h : i.val < 147636
          case pos =>
            by_cases h : i.val < 147634
            case pos =>
              have hir : i = (147633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_147633
            case neg =>
              by_cases h : i.val < 147635
              case pos =>
                have hir : i = (147634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147634
              case neg =>
                have hir : i = (147635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147635
          case neg =>
            by_cases h : i.val < 147638
            case pos =>
              by_cases h : i.val < 147637
              case pos =>
                have hir : i = (147636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147636
              case neg =>
                have hir : i = (147637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147637
            case neg =>
              by_cases h : i.val < 147639
              case pos =>
                have hir : i = (147638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147638
              case neg =>
                have hir : i = (147639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_147639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I139

end Elkies28.K28ScalarFactorization.Intervals
