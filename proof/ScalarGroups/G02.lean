import ScalarRows.H019
import ScalarRows.H020
import ScalarRows.H021
import ScalarRows.H022
import ScalarRows.H023
import ScalarRows.H024
import ScalarRows.H025
import ScalarRows.H026
import ScalarRows.H027
import ScalarRows.H028
import ScalarRows.H029

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [135640,135740). -/
theorem I020 (i : Fin 149155) (hlo : 135640 ≤ i.val) (hhi : i.val < 135740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 135690
  case pos =>
    by_cases h : i.val < 135665
    case pos =>
      by_cases h : i.val < 135652
      case pos =>
        by_cases h : i.val < 135646
        case pos =>
          by_cases h : i.val < 135643
          case pos =>
            by_cases h : i.val < 135641
            case pos =>
              have hir : i = (135640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135640
            case neg =>
              by_cases h : i.val < 135642
              case pos =>
                have hir : i = (135641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135641
              case neg =>
                have hir : i = (135642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135642
          case neg =>
            by_cases h : i.val < 135644
            case pos =>
              have hir : i = (135643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135643
            case neg =>
              by_cases h : i.val < 135645
              case pos =>
                have hir : i = (135644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135644
              case neg =>
                have hir : i = (135645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135645
        case neg =>
          by_cases h : i.val < 135649
          case pos =>
            by_cases h : i.val < 135647
            case pos =>
              have hir : i = (135646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135646
            case neg =>
              by_cases h : i.val < 135648
              case pos =>
                have hir : i = (135647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135647
              case neg =>
                have hir : i = (135648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135648
          case neg =>
            by_cases h : i.val < 135650
            case pos =>
              have hir : i = (135649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135649
            case neg =>
              by_cases h : i.val < 135651
              case pos =>
                have hir : i = (135650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135650
              case neg =>
                have hir : i = (135651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135651
      case neg =>
        by_cases h : i.val < 135658
        case pos =>
          by_cases h : i.val < 135655
          case pos =>
            by_cases h : i.val < 135653
            case pos =>
              have hir : i = (135652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135652
            case neg =>
              by_cases h : i.val < 135654
              case pos =>
                have hir : i = (135653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135653
              case neg =>
                have hir : i = (135654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135654
          case neg =>
            by_cases h : i.val < 135656
            case pos =>
              have hir : i = (135655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135655
            case neg =>
              by_cases h : i.val < 135657
              case pos =>
                have hir : i = (135656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135656
              case neg =>
                have hir : i = (135657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135657
        case neg =>
          by_cases h : i.val < 135661
          case pos =>
            by_cases h : i.val < 135659
            case pos =>
              have hir : i = (135658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135658
            case neg =>
              by_cases h : i.val < 135660
              case pos =>
                have hir : i = (135659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135659
              case neg =>
                have hir : i = (135660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135660
          case neg =>
            by_cases h : i.val < 135663
            case pos =>
              by_cases h : i.val < 135662
              case pos =>
                have hir : i = (135661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135661
              case neg =>
                have hir : i = (135662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135662
            case neg =>
              by_cases h : i.val < 135664
              case pos =>
                have hir : i = (135663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135663
              case neg =>
                have hir : i = (135664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135664
    case neg =>
      by_cases h : i.val < 135677
      case pos =>
        by_cases h : i.val < 135671
        case pos =>
          by_cases h : i.val < 135668
          case pos =>
            by_cases h : i.val < 135666
            case pos =>
              have hir : i = (135665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135665
            case neg =>
              by_cases h : i.val < 135667
              case pos =>
                have hir : i = (135666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135666
              case neg =>
                have hir : i = (135667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135667
          case neg =>
            by_cases h : i.val < 135669
            case pos =>
              have hir : i = (135668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135668
            case neg =>
              by_cases h : i.val < 135670
              case pos =>
                have hir : i = (135669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135669
              case neg =>
                have hir : i = (135670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135670
        case neg =>
          by_cases h : i.val < 135674
          case pos =>
            by_cases h : i.val < 135672
            case pos =>
              have hir : i = (135671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135671
            case neg =>
              by_cases h : i.val < 135673
              case pos =>
                have hir : i = (135672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135672
              case neg =>
                have hir : i = (135673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135673
          case neg =>
            by_cases h : i.val < 135675
            case pos =>
              have hir : i = (135674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135674
            case neg =>
              by_cases h : i.val < 135676
              case pos =>
                have hir : i = (135675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135675
              case neg =>
                have hir : i = (135676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135676
      case neg =>
        by_cases h : i.val < 135683
        case pos =>
          by_cases h : i.val < 135680
          case pos =>
            by_cases h : i.val < 135678
            case pos =>
              have hir : i = (135677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135677
            case neg =>
              by_cases h : i.val < 135679
              case pos =>
                have hir : i = (135678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135678
              case neg =>
                have hir : i = (135679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135679
          case neg =>
            by_cases h : i.val < 135681
            case pos =>
              have hir : i = (135680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135680
            case neg =>
              by_cases h : i.val < 135682
              case pos =>
                have hir : i = (135681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135681
              case neg =>
                have hir : i = (135682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135682
        case neg =>
          by_cases h : i.val < 135686
          case pos =>
            by_cases h : i.val < 135684
            case pos =>
              have hir : i = (135683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135683
            case neg =>
              by_cases h : i.val < 135685
              case pos =>
                have hir : i = (135684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135684
              case neg =>
                have hir : i = (135685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135685
          case neg =>
            by_cases h : i.val < 135688
            case pos =>
              by_cases h : i.val < 135687
              case pos =>
                have hir : i = (135686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135686
              case neg =>
                have hir : i = (135687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135687
            case neg =>
              by_cases h : i.val < 135689
              case pos =>
                have hir : i = (135688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135688
              case neg =>
                have hir : i = (135689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135689
  case neg =>
    by_cases h : i.val < 135715
    case pos =>
      by_cases h : i.val < 135702
      case pos =>
        by_cases h : i.val < 135696
        case pos =>
          by_cases h : i.val < 135693
          case pos =>
            by_cases h : i.val < 135691
            case pos =>
              have hir : i = (135690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135690
            case neg =>
              by_cases h : i.val < 135692
              case pos =>
                have hir : i = (135691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135691
              case neg =>
                have hir : i = (135692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135692
          case neg =>
            by_cases h : i.val < 135694
            case pos =>
              have hir : i = (135693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135693
            case neg =>
              by_cases h : i.val < 135695
              case pos =>
                have hir : i = (135694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135694
              case neg =>
                have hir : i = (135695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135695
        case neg =>
          by_cases h : i.val < 135699
          case pos =>
            by_cases h : i.val < 135697
            case pos =>
              have hir : i = (135696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135696
            case neg =>
              by_cases h : i.val < 135698
              case pos =>
                have hir : i = (135697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135697
              case neg =>
                have hir : i = (135698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135698
          case neg =>
            by_cases h : i.val < 135700
            case pos =>
              have hir : i = (135699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135699
            case neg =>
              by_cases h : i.val < 135701
              case pos =>
                have hir : i = (135700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135700
              case neg =>
                have hir : i = (135701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135701
      case neg =>
        by_cases h : i.val < 135708
        case pos =>
          by_cases h : i.val < 135705
          case pos =>
            by_cases h : i.val < 135703
            case pos =>
              have hir : i = (135702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135702
            case neg =>
              by_cases h : i.val < 135704
              case pos =>
                have hir : i = (135703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135703
              case neg =>
                have hir : i = (135704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135704
          case neg =>
            by_cases h : i.val < 135706
            case pos =>
              have hir : i = (135705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135705
            case neg =>
              by_cases h : i.val < 135707
              case pos =>
                have hir : i = (135706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135706
              case neg =>
                have hir : i = (135707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135707
        case neg =>
          by_cases h : i.val < 135711
          case pos =>
            by_cases h : i.val < 135709
            case pos =>
              have hir : i = (135708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135708
            case neg =>
              by_cases h : i.val < 135710
              case pos =>
                have hir : i = (135709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135709
              case neg =>
                have hir : i = (135710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135710
          case neg =>
            by_cases h : i.val < 135713
            case pos =>
              by_cases h : i.val < 135712
              case pos =>
                have hir : i = (135711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135711
              case neg =>
                have hir : i = (135712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135712
            case neg =>
              by_cases h : i.val < 135714
              case pos =>
                have hir : i = (135713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135713
              case neg =>
                have hir : i = (135714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135714
    case neg =>
      by_cases h : i.val < 135727
      case pos =>
        by_cases h : i.val < 135721
        case pos =>
          by_cases h : i.val < 135718
          case pos =>
            by_cases h : i.val < 135716
            case pos =>
              have hir : i = (135715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135715
            case neg =>
              by_cases h : i.val < 135717
              case pos =>
                have hir : i = (135716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135716
              case neg =>
                have hir : i = (135717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135717
          case neg =>
            by_cases h : i.val < 135719
            case pos =>
              have hir : i = (135718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135718
            case neg =>
              by_cases h : i.val < 135720
              case pos =>
                have hir : i = (135719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135719
              case neg =>
                have hir : i = (135720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135720
        case neg =>
          by_cases h : i.val < 135724
          case pos =>
            by_cases h : i.val < 135722
            case pos =>
              have hir : i = (135721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135721
            case neg =>
              by_cases h : i.val < 135723
              case pos =>
                have hir : i = (135722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135722
              case neg =>
                have hir : i = (135723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135723
          case neg =>
            by_cases h : i.val < 135725
            case pos =>
              have hir : i = (135724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135724
            case neg =>
              by_cases h : i.val < 135726
              case pos =>
                have hir : i = (135725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135725
              case neg =>
                have hir : i = (135726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135726
      case neg =>
        by_cases h : i.val < 135733
        case pos =>
          by_cases h : i.val < 135730
          case pos =>
            by_cases h : i.val < 135728
            case pos =>
              have hir : i = (135727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135727
            case neg =>
              by_cases h : i.val < 135729
              case pos =>
                have hir : i = (135728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135728
              case neg =>
                have hir : i = (135729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135729
          case neg =>
            by_cases h : i.val < 135731
            case pos =>
              have hir : i = (135730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135730
            case neg =>
              by_cases h : i.val < 135732
              case pos =>
                have hir : i = (135731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135731
              case neg =>
                have hir : i = (135732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135732
        case neg =>
          by_cases h : i.val < 135736
          case pos =>
            by_cases h : i.val < 135734
            case pos =>
              have hir : i = (135733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135733
            case neg =>
              by_cases h : i.val < 135735
              case pos =>
                have hir : i = (135734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135734
              case neg =>
                have hir : i = (135735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135735
          case neg =>
            by_cases h : i.val < 135738
            case pos =>
              by_cases h : i.val < 135737
              case pos =>
                have hir : i = (135736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135736
              case neg =>
                have hir : i = (135737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135737
            case neg =>
              by_cases h : i.val < 135739
              case pos =>
                have hir : i = (135738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135738
              case neg =>
                have hir : i = (135739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I020

/-- The complete scalar relation interval [135740,135840). -/
theorem I021 (i : Fin 149155) (hlo : 135740 ≤ i.val) (hhi : i.val < 135840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 135790
  case pos =>
    by_cases h : i.val < 135765
    case pos =>
      by_cases h : i.val < 135752
      case pos =>
        by_cases h : i.val < 135746
        case pos =>
          by_cases h : i.val < 135743
          case pos =>
            by_cases h : i.val < 135741
            case pos =>
              have hir : i = (135740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135740
            case neg =>
              by_cases h : i.val < 135742
              case pos =>
                have hir : i = (135741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135741
              case neg =>
                have hir : i = (135742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135742
          case neg =>
            by_cases h : i.val < 135744
            case pos =>
              have hir : i = (135743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135743
            case neg =>
              by_cases h : i.val < 135745
              case pos =>
                have hir : i = (135744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135744
              case neg =>
                have hir : i = (135745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135745
        case neg =>
          by_cases h : i.val < 135749
          case pos =>
            by_cases h : i.val < 135747
            case pos =>
              have hir : i = (135746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135746
            case neg =>
              by_cases h : i.val < 135748
              case pos =>
                have hir : i = (135747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135747
              case neg =>
                have hir : i = (135748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135748
          case neg =>
            by_cases h : i.val < 135750
            case pos =>
              have hir : i = (135749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135749
            case neg =>
              by_cases h : i.val < 135751
              case pos =>
                have hir : i = (135750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135750
              case neg =>
                have hir : i = (135751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135751
      case neg =>
        by_cases h : i.val < 135758
        case pos =>
          by_cases h : i.val < 135755
          case pos =>
            by_cases h : i.val < 135753
            case pos =>
              have hir : i = (135752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135752
            case neg =>
              by_cases h : i.val < 135754
              case pos =>
                have hir : i = (135753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135753
              case neg =>
                have hir : i = (135754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135754
          case neg =>
            by_cases h : i.val < 135756
            case pos =>
              have hir : i = (135755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135755
            case neg =>
              by_cases h : i.val < 135757
              case pos =>
                have hir : i = (135756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135756
              case neg =>
                have hir : i = (135757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135757
        case neg =>
          by_cases h : i.val < 135761
          case pos =>
            by_cases h : i.val < 135759
            case pos =>
              have hir : i = (135758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135758
            case neg =>
              by_cases h : i.val < 135760
              case pos =>
                have hir : i = (135759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135759
              case neg =>
                have hir : i = (135760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135760
          case neg =>
            by_cases h : i.val < 135763
            case pos =>
              by_cases h : i.val < 135762
              case pos =>
                have hir : i = (135761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135761
              case neg =>
                have hir : i = (135762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135762
            case neg =>
              by_cases h : i.val < 135764
              case pos =>
                have hir : i = (135763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135763
              case neg =>
                have hir : i = (135764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135764
    case neg =>
      by_cases h : i.val < 135777
      case pos =>
        by_cases h : i.val < 135771
        case pos =>
          by_cases h : i.val < 135768
          case pos =>
            by_cases h : i.val < 135766
            case pos =>
              have hir : i = (135765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135765
            case neg =>
              by_cases h : i.val < 135767
              case pos =>
                have hir : i = (135766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135766
              case neg =>
                have hir : i = (135767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135767
          case neg =>
            by_cases h : i.val < 135769
            case pos =>
              have hir : i = (135768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135768
            case neg =>
              by_cases h : i.val < 135770
              case pos =>
                have hir : i = (135769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135769
              case neg =>
                have hir : i = (135770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135770
        case neg =>
          by_cases h : i.val < 135774
          case pos =>
            by_cases h : i.val < 135772
            case pos =>
              have hir : i = (135771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135771
            case neg =>
              by_cases h : i.val < 135773
              case pos =>
                have hir : i = (135772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135772
              case neg =>
                have hir : i = (135773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135773
          case neg =>
            by_cases h : i.val < 135775
            case pos =>
              have hir : i = (135774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135774
            case neg =>
              by_cases h : i.val < 135776
              case pos =>
                have hir : i = (135775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135775
              case neg =>
                have hir : i = (135776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135776
      case neg =>
        by_cases h : i.val < 135783
        case pos =>
          by_cases h : i.val < 135780
          case pos =>
            by_cases h : i.val < 135778
            case pos =>
              have hir : i = (135777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135777
            case neg =>
              by_cases h : i.val < 135779
              case pos =>
                have hir : i = (135778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135778
              case neg =>
                have hir : i = (135779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135779
          case neg =>
            by_cases h : i.val < 135781
            case pos =>
              have hir : i = (135780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135780
            case neg =>
              by_cases h : i.val < 135782
              case pos =>
                have hir : i = (135781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135781
              case neg =>
                have hir : i = (135782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135782
        case neg =>
          by_cases h : i.val < 135786
          case pos =>
            by_cases h : i.val < 135784
            case pos =>
              have hir : i = (135783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135783
            case neg =>
              by_cases h : i.val < 135785
              case pos =>
                have hir : i = (135784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135784
              case neg =>
                have hir : i = (135785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135785
          case neg =>
            by_cases h : i.val < 135788
            case pos =>
              by_cases h : i.val < 135787
              case pos =>
                have hir : i = (135786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135786
              case neg =>
                have hir : i = (135787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135787
            case neg =>
              by_cases h : i.val < 135789
              case pos =>
                have hir : i = (135788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135788
              case neg =>
                have hir : i = (135789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135789
  case neg =>
    by_cases h : i.val < 135815
    case pos =>
      by_cases h : i.val < 135802
      case pos =>
        by_cases h : i.val < 135796
        case pos =>
          by_cases h : i.val < 135793
          case pos =>
            by_cases h : i.val < 135791
            case pos =>
              have hir : i = (135790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135790
            case neg =>
              by_cases h : i.val < 135792
              case pos =>
                have hir : i = (135791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135791
              case neg =>
                have hir : i = (135792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135792
          case neg =>
            by_cases h : i.val < 135794
            case pos =>
              have hir : i = (135793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135793
            case neg =>
              by_cases h : i.val < 135795
              case pos =>
                have hir : i = (135794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135794
              case neg =>
                have hir : i = (135795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135795
        case neg =>
          by_cases h : i.val < 135799
          case pos =>
            by_cases h : i.val < 135797
            case pos =>
              have hir : i = (135796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135796
            case neg =>
              by_cases h : i.val < 135798
              case pos =>
                have hir : i = (135797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135797
              case neg =>
                have hir : i = (135798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135798
          case neg =>
            by_cases h : i.val < 135800
            case pos =>
              have hir : i = (135799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135799
            case neg =>
              by_cases h : i.val < 135801
              case pos =>
                have hir : i = (135800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135800
              case neg =>
                have hir : i = (135801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135801
      case neg =>
        by_cases h : i.val < 135808
        case pos =>
          by_cases h : i.val < 135805
          case pos =>
            by_cases h : i.val < 135803
            case pos =>
              have hir : i = (135802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135802
            case neg =>
              by_cases h : i.val < 135804
              case pos =>
                have hir : i = (135803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135803
              case neg =>
                have hir : i = (135804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135804
          case neg =>
            by_cases h : i.val < 135806
            case pos =>
              have hir : i = (135805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135805
            case neg =>
              by_cases h : i.val < 135807
              case pos =>
                have hir : i = (135806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135806
              case neg =>
                have hir : i = (135807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135807
        case neg =>
          by_cases h : i.val < 135811
          case pos =>
            by_cases h : i.val < 135809
            case pos =>
              have hir : i = (135808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135808
            case neg =>
              by_cases h : i.val < 135810
              case pos =>
                have hir : i = (135809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135809
              case neg =>
                have hir : i = (135810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135810
          case neg =>
            by_cases h : i.val < 135813
            case pos =>
              by_cases h : i.val < 135812
              case pos =>
                have hir : i = (135811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135811
              case neg =>
                have hir : i = (135812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135812
            case neg =>
              by_cases h : i.val < 135814
              case pos =>
                have hir : i = (135813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135813
              case neg =>
                have hir : i = (135814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135814
    case neg =>
      by_cases h : i.val < 135827
      case pos =>
        by_cases h : i.val < 135821
        case pos =>
          by_cases h : i.val < 135818
          case pos =>
            by_cases h : i.val < 135816
            case pos =>
              have hir : i = (135815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135815
            case neg =>
              by_cases h : i.val < 135817
              case pos =>
                have hir : i = (135816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135816
              case neg =>
                have hir : i = (135817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135817
          case neg =>
            by_cases h : i.val < 135819
            case pos =>
              have hir : i = (135818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135818
            case neg =>
              by_cases h : i.val < 135820
              case pos =>
                have hir : i = (135819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135819
              case neg =>
                have hir : i = (135820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135820
        case neg =>
          by_cases h : i.val < 135824
          case pos =>
            by_cases h : i.val < 135822
            case pos =>
              have hir : i = (135821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135821
            case neg =>
              by_cases h : i.val < 135823
              case pos =>
                have hir : i = (135822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135822
              case neg =>
                have hir : i = (135823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135823
          case neg =>
            by_cases h : i.val < 135825
            case pos =>
              have hir : i = (135824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135824
            case neg =>
              by_cases h : i.val < 135826
              case pos =>
                have hir : i = (135825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135825
              case neg =>
                have hir : i = (135826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135826
      case neg =>
        by_cases h : i.val < 135833
        case pos =>
          by_cases h : i.val < 135830
          case pos =>
            by_cases h : i.val < 135828
            case pos =>
              have hir : i = (135827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135827
            case neg =>
              by_cases h : i.val < 135829
              case pos =>
                have hir : i = (135828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135828
              case neg =>
                have hir : i = (135829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135829
          case neg =>
            by_cases h : i.val < 135831
            case pos =>
              have hir : i = (135830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135830
            case neg =>
              by_cases h : i.val < 135832
              case pos =>
                have hir : i = (135831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135831
              case neg =>
                have hir : i = (135832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135832
        case neg =>
          by_cases h : i.val < 135836
          case pos =>
            by_cases h : i.val < 135834
            case pos =>
              have hir : i = (135833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135833
            case neg =>
              by_cases h : i.val < 135835
              case pos =>
                have hir : i = (135834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135834
              case neg =>
                have hir : i = (135835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135835
          case neg =>
            by_cases h : i.val < 135838
            case pos =>
              by_cases h : i.val < 135837
              case pos =>
                have hir : i = (135836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135836
              case neg =>
                have hir : i = (135837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135837
            case neg =>
              by_cases h : i.val < 135839
              case pos =>
                have hir : i = (135838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135838
              case neg =>
                have hir : i = (135839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I021

/-- The complete scalar relation interval [135840,135940). -/
theorem I022 (i : Fin 149155) (hlo : 135840 ≤ i.val) (hhi : i.val < 135940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 135890
  case pos =>
    by_cases h : i.val < 135865
    case pos =>
      by_cases h : i.val < 135852
      case pos =>
        by_cases h : i.val < 135846
        case pos =>
          by_cases h : i.val < 135843
          case pos =>
            by_cases h : i.val < 135841
            case pos =>
              have hir : i = (135840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135840
            case neg =>
              by_cases h : i.val < 135842
              case pos =>
                have hir : i = (135841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135841
              case neg =>
                have hir : i = (135842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135842
          case neg =>
            by_cases h : i.val < 135844
            case pos =>
              have hir : i = (135843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135843
            case neg =>
              by_cases h : i.val < 135845
              case pos =>
                have hir : i = (135844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135844
              case neg =>
                have hir : i = (135845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135845
        case neg =>
          by_cases h : i.val < 135849
          case pos =>
            by_cases h : i.val < 135847
            case pos =>
              have hir : i = (135846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135846
            case neg =>
              by_cases h : i.val < 135848
              case pos =>
                have hir : i = (135847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135847
              case neg =>
                have hir : i = (135848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135848
          case neg =>
            by_cases h : i.val < 135850
            case pos =>
              have hir : i = (135849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135849
            case neg =>
              by_cases h : i.val < 135851
              case pos =>
                have hir : i = (135850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135850
              case neg =>
                have hir : i = (135851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135851
      case neg =>
        by_cases h : i.val < 135858
        case pos =>
          by_cases h : i.val < 135855
          case pos =>
            by_cases h : i.val < 135853
            case pos =>
              have hir : i = (135852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135852
            case neg =>
              by_cases h : i.val < 135854
              case pos =>
                have hir : i = (135853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135853
              case neg =>
                have hir : i = (135854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135854
          case neg =>
            by_cases h : i.val < 135856
            case pos =>
              have hir : i = (135855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135855
            case neg =>
              by_cases h : i.val < 135857
              case pos =>
                have hir : i = (135856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135856
              case neg =>
                have hir : i = (135857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135857
        case neg =>
          by_cases h : i.val < 135861
          case pos =>
            by_cases h : i.val < 135859
            case pos =>
              have hir : i = (135858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135858
            case neg =>
              by_cases h : i.val < 135860
              case pos =>
                have hir : i = (135859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135859
              case neg =>
                have hir : i = (135860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135860
          case neg =>
            by_cases h : i.val < 135863
            case pos =>
              by_cases h : i.val < 135862
              case pos =>
                have hir : i = (135861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135861
              case neg =>
                have hir : i = (135862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135862
            case neg =>
              by_cases h : i.val < 135864
              case pos =>
                have hir : i = (135863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135863
              case neg =>
                have hir : i = (135864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135864
    case neg =>
      by_cases h : i.val < 135877
      case pos =>
        by_cases h : i.val < 135871
        case pos =>
          by_cases h : i.val < 135868
          case pos =>
            by_cases h : i.val < 135866
            case pos =>
              have hir : i = (135865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135865
            case neg =>
              by_cases h : i.val < 135867
              case pos =>
                have hir : i = (135866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135866
              case neg =>
                have hir : i = (135867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135867
          case neg =>
            by_cases h : i.val < 135869
            case pos =>
              have hir : i = (135868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135868
            case neg =>
              by_cases h : i.val < 135870
              case pos =>
                have hir : i = (135869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135869
              case neg =>
                have hir : i = (135870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135870
        case neg =>
          by_cases h : i.val < 135874
          case pos =>
            by_cases h : i.val < 135872
            case pos =>
              have hir : i = (135871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135871
            case neg =>
              by_cases h : i.val < 135873
              case pos =>
                have hir : i = (135872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135872
              case neg =>
                have hir : i = (135873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135873
          case neg =>
            by_cases h : i.val < 135875
            case pos =>
              have hir : i = (135874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135874
            case neg =>
              by_cases h : i.val < 135876
              case pos =>
                have hir : i = (135875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135875
              case neg =>
                have hir : i = (135876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135876
      case neg =>
        by_cases h : i.val < 135883
        case pos =>
          by_cases h : i.val < 135880
          case pos =>
            by_cases h : i.val < 135878
            case pos =>
              have hir : i = (135877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135877
            case neg =>
              by_cases h : i.val < 135879
              case pos =>
                have hir : i = (135878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135878
              case neg =>
                have hir : i = (135879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135879
          case neg =>
            by_cases h : i.val < 135881
            case pos =>
              have hir : i = (135880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135880
            case neg =>
              by_cases h : i.val < 135882
              case pos =>
                have hir : i = (135881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135881
              case neg =>
                have hir : i = (135882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135882
        case neg =>
          by_cases h : i.val < 135886
          case pos =>
            by_cases h : i.val < 135884
            case pos =>
              have hir : i = (135883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135883
            case neg =>
              by_cases h : i.val < 135885
              case pos =>
                have hir : i = (135884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135884
              case neg =>
                have hir : i = (135885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135885
          case neg =>
            by_cases h : i.val < 135888
            case pos =>
              by_cases h : i.val < 135887
              case pos =>
                have hir : i = (135886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135886
              case neg =>
                have hir : i = (135887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135887
            case neg =>
              by_cases h : i.val < 135889
              case pos =>
                have hir : i = (135888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135888
              case neg =>
                have hir : i = (135889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135889
  case neg =>
    by_cases h : i.val < 135915
    case pos =>
      by_cases h : i.val < 135902
      case pos =>
        by_cases h : i.val < 135896
        case pos =>
          by_cases h : i.val < 135893
          case pos =>
            by_cases h : i.val < 135891
            case pos =>
              have hir : i = (135890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135890
            case neg =>
              by_cases h : i.val < 135892
              case pos =>
                have hir : i = (135891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135891
              case neg =>
                have hir : i = (135892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135892
          case neg =>
            by_cases h : i.val < 135894
            case pos =>
              have hir : i = (135893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135893
            case neg =>
              by_cases h : i.val < 135895
              case pos =>
                have hir : i = (135894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135894
              case neg =>
                have hir : i = (135895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135895
        case neg =>
          by_cases h : i.val < 135899
          case pos =>
            by_cases h : i.val < 135897
            case pos =>
              have hir : i = (135896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135896
            case neg =>
              by_cases h : i.val < 135898
              case pos =>
                have hir : i = (135897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135897
              case neg =>
                have hir : i = (135898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135898
          case neg =>
            by_cases h : i.val < 135900
            case pos =>
              have hir : i = (135899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135899
            case neg =>
              by_cases h : i.val < 135901
              case pos =>
                have hir : i = (135900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135900
              case neg =>
                have hir : i = (135901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135901
      case neg =>
        by_cases h : i.val < 135908
        case pos =>
          by_cases h : i.val < 135905
          case pos =>
            by_cases h : i.val < 135903
            case pos =>
              have hir : i = (135902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135902
            case neg =>
              by_cases h : i.val < 135904
              case pos =>
                have hir : i = (135903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135903
              case neg =>
                have hir : i = (135904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135904
          case neg =>
            by_cases h : i.val < 135906
            case pos =>
              have hir : i = (135905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135905
            case neg =>
              by_cases h : i.val < 135907
              case pos =>
                have hir : i = (135906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135906
              case neg =>
                have hir : i = (135907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135907
        case neg =>
          by_cases h : i.val < 135911
          case pos =>
            by_cases h : i.val < 135909
            case pos =>
              have hir : i = (135908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135908
            case neg =>
              by_cases h : i.val < 135910
              case pos =>
                have hir : i = (135909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135909
              case neg =>
                have hir : i = (135910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135910
          case neg =>
            by_cases h : i.val < 135913
            case pos =>
              by_cases h : i.val < 135912
              case pos =>
                have hir : i = (135911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135911
              case neg =>
                have hir : i = (135912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135912
            case neg =>
              by_cases h : i.val < 135914
              case pos =>
                have hir : i = (135913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135913
              case neg =>
                have hir : i = (135914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135914
    case neg =>
      by_cases h : i.val < 135927
      case pos =>
        by_cases h : i.val < 135921
        case pos =>
          by_cases h : i.val < 135918
          case pos =>
            by_cases h : i.val < 135916
            case pos =>
              have hir : i = (135915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135915
            case neg =>
              by_cases h : i.val < 135917
              case pos =>
                have hir : i = (135916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135916
              case neg =>
                have hir : i = (135917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135917
          case neg =>
            by_cases h : i.val < 135919
            case pos =>
              have hir : i = (135918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135918
            case neg =>
              by_cases h : i.val < 135920
              case pos =>
                have hir : i = (135919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135919
              case neg =>
                have hir : i = (135920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135920
        case neg =>
          by_cases h : i.val < 135924
          case pos =>
            by_cases h : i.val < 135922
            case pos =>
              have hir : i = (135921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135921
            case neg =>
              by_cases h : i.val < 135923
              case pos =>
                have hir : i = (135922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135922
              case neg =>
                have hir : i = (135923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135923
          case neg =>
            by_cases h : i.val < 135925
            case pos =>
              have hir : i = (135924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135924
            case neg =>
              by_cases h : i.val < 135926
              case pos =>
                have hir : i = (135925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135925
              case neg =>
                have hir : i = (135926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135926
      case neg =>
        by_cases h : i.val < 135933
        case pos =>
          by_cases h : i.val < 135930
          case pos =>
            by_cases h : i.val < 135928
            case pos =>
              have hir : i = (135927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135927
            case neg =>
              by_cases h : i.val < 135929
              case pos =>
                have hir : i = (135928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135928
              case neg =>
                have hir : i = (135929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135929
          case neg =>
            by_cases h : i.val < 135931
            case pos =>
              have hir : i = (135930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135930
            case neg =>
              by_cases h : i.val < 135932
              case pos =>
                have hir : i = (135931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135931
              case neg =>
                have hir : i = (135932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135932
        case neg =>
          by_cases h : i.val < 135936
          case pos =>
            by_cases h : i.val < 135934
            case pos =>
              have hir : i = (135933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135933
            case neg =>
              by_cases h : i.val < 135935
              case pos =>
                have hir : i = (135934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135934
              case neg =>
                have hir : i = (135935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135935
          case neg =>
            by_cases h : i.val < 135938
            case pos =>
              by_cases h : i.val < 135937
              case pos =>
                have hir : i = (135936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135936
              case neg =>
                have hir : i = (135937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135937
            case neg =>
              by_cases h : i.val < 135939
              case pos =>
                have hir : i = (135938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135938
              case neg =>
                have hir : i = (135939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I022

/-- The complete scalar relation interval [135940,136040). -/
theorem I023 (i : Fin 149155) (hlo : 135940 ≤ i.val) (hhi : i.val < 136040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 135990
  case pos =>
    by_cases h : i.val < 135965
    case pos =>
      by_cases h : i.val < 135952
      case pos =>
        by_cases h : i.val < 135946
        case pos =>
          by_cases h : i.val < 135943
          case pos =>
            by_cases h : i.val < 135941
            case pos =>
              have hir : i = (135940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135940
            case neg =>
              by_cases h : i.val < 135942
              case pos =>
                have hir : i = (135941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135941
              case neg =>
                have hir : i = (135942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135942
          case neg =>
            by_cases h : i.val < 135944
            case pos =>
              have hir : i = (135943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135943
            case neg =>
              by_cases h : i.val < 135945
              case pos =>
                have hir : i = (135944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135944
              case neg =>
                have hir : i = (135945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135945
        case neg =>
          by_cases h : i.val < 135949
          case pos =>
            by_cases h : i.val < 135947
            case pos =>
              have hir : i = (135946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135946
            case neg =>
              by_cases h : i.val < 135948
              case pos =>
                have hir : i = (135947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135947
              case neg =>
                have hir : i = (135948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135948
          case neg =>
            by_cases h : i.val < 135950
            case pos =>
              have hir : i = (135949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135949
            case neg =>
              by_cases h : i.val < 135951
              case pos =>
                have hir : i = (135950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135950
              case neg =>
                have hir : i = (135951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135951
      case neg =>
        by_cases h : i.val < 135958
        case pos =>
          by_cases h : i.val < 135955
          case pos =>
            by_cases h : i.val < 135953
            case pos =>
              have hir : i = (135952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135952
            case neg =>
              by_cases h : i.val < 135954
              case pos =>
                have hir : i = (135953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135953
              case neg =>
                have hir : i = (135954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135954
          case neg =>
            by_cases h : i.val < 135956
            case pos =>
              have hir : i = (135955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135955
            case neg =>
              by_cases h : i.val < 135957
              case pos =>
                have hir : i = (135956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135956
              case neg =>
                have hir : i = (135957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135957
        case neg =>
          by_cases h : i.val < 135961
          case pos =>
            by_cases h : i.val < 135959
            case pos =>
              have hir : i = (135958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135958
            case neg =>
              by_cases h : i.val < 135960
              case pos =>
                have hir : i = (135959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135959
              case neg =>
                have hir : i = (135960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135960
          case neg =>
            by_cases h : i.val < 135963
            case pos =>
              by_cases h : i.val < 135962
              case pos =>
                have hir : i = (135961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135961
              case neg =>
                have hir : i = (135962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135962
            case neg =>
              by_cases h : i.val < 135964
              case pos =>
                have hir : i = (135963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135963
              case neg =>
                have hir : i = (135964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135964
    case neg =>
      by_cases h : i.val < 135977
      case pos =>
        by_cases h : i.val < 135971
        case pos =>
          by_cases h : i.val < 135968
          case pos =>
            by_cases h : i.val < 135966
            case pos =>
              have hir : i = (135965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135965
            case neg =>
              by_cases h : i.val < 135967
              case pos =>
                have hir : i = (135966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135966
              case neg =>
                have hir : i = (135967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135967
          case neg =>
            by_cases h : i.val < 135969
            case pos =>
              have hir : i = (135968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135968
            case neg =>
              by_cases h : i.val < 135970
              case pos =>
                have hir : i = (135969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135969
              case neg =>
                have hir : i = (135970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135970
        case neg =>
          by_cases h : i.val < 135974
          case pos =>
            by_cases h : i.val < 135972
            case pos =>
              have hir : i = (135971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135971
            case neg =>
              by_cases h : i.val < 135973
              case pos =>
                have hir : i = (135972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135972
              case neg =>
                have hir : i = (135973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135973
          case neg =>
            by_cases h : i.val < 135975
            case pos =>
              have hir : i = (135974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135974
            case neg =>
              by_cases h : i.val < 135976
              case pos =>
                have hir : i = (135975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135975
              case neg =>
                have hir : i = (135976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135976
      case neg =>
        by_cases h : i.val < 135983
        case pos =>
          by_cases h : i.val < 135980
          case pos =>
            by_cases h : i.val < 135978
            case pos =>
              have hir : i = (135977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135977
            case neg =>
              by_cases h : i.val < 135979
              case pos =>
                have hir : i = (135978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135978
              case neg =>
                have hir : i = (135979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135979
          case neg =>
            by_cases h : i.val < 135981
            case pos =>
              have hir : i = (135980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135980
            case neg =>
              by_cases h : i.val < 135982
              case pos =>
                have hir : i = (135981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135981
              case neg =>
                have hir : i = (135982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135982
        case neg =>
          by_cases h : i.val < 135986
          case pos =>
            by_cases h : i.val < 135984
            case pos =>
              have hir : i = (135983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135983
            case neg =>
              by_cases h : i.val < 135985
              case pos =>
                have hir : i = (135984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135984
              case neg =>
                have hir : i = (135985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135985
          case neg =>
            by_cases h : i.val < 135988
            case pos =>
              by_cases h : i.val < 135987
              case pos =>
                have hir : i = (135986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135986
              case neg =>
                have hir : i = (135987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135987
            case neg =>
              by_cases h : i.val < 135989
              case pos =>
                have hir : i = (135988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135988
              case neg =>
                have hir : i = (135989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135989
  case neg =>
    by_cases h : i.val < 136015
    case pos =>
      by_cases h : i.val < 136002
      case pos =>
        by_cases h : i.val < 135996
        case pos =>
          by_cases h : i.val < 135993
          case pos =>
            by_cases h : i.val < 135991
            case pos =>
              have hir : i = (135990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135990
            case neg =>
              by_cases h : i.val < 135992
              case pos =>
                have hir : i = (135991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135991
              case neg =>
                have hir : i = (135992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135992
          case neg =>
            by_cases h : i.val < 135994
            case pos =>
              have hir : i = (135993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135993
            case neg =>
              by_cases h : i.val < 135995
              case pos =>
                have hir : i = (135994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135994
              case neg =>
                have hir : i = (135995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135995
        case neg =>
          by_cases h : i.val < 135999
          case pos =>
            by_cases h : i.val < 135997
            case pos =>
              have hir : i = (135996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135996
            case neg =>
              by_cases h : i.val < 135998
              case pos =>
                have hir : i = (135997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135997
              case neg =>
                have hir : i = (135998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_135998
          case neg =>
            by_cases h : i.val < 136000
            case pos =>
              have hir : i = (135999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_135999
            case neg =>
              by_cases h : i.val < 136001
              case pos =>
                have hir : i = (136000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136000
              case neg =>
                have hir : i = (136001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136001
      case neg =>
        by_cases h : i.val < 136008
        case pos =>
          by_cases h : i.val < 136005
          case pos =>
            by_cases h : i.val < 136003
            case pos =>
              have hir : i = (136002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136002
            case neg =>
              by_cases h : i.val < 136004
              case pos =>
                have hir : i = (136003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136003
              case neg =>
                have hir : i = (136004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136004
          case neg =>
            by_cases h : i.val < 136006
            case pos =>
              have hir : i = (136005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136005
            case neg =>
              by_cases h : i.val < 136007
              case pos =>
                have hir : i = (136006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136006
              case neg =>
                have hir : i = (136007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136007
        case neg =>
          by_cases h : i.val < 136011
          case pos =>
            by_cases h : i.val < 136009
            case pos =>
              have hir : i = (136008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136008
            case neg =>
              by_cases h : i.val < 136010
              case pos =>
                have hir : i = (136009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136009
              case neg =>
                have hir : i = (136010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136010
          case neg =>
            by_cases h : i.val < 136013
            case pos =>
              by_cases h : i.val < 136012
              case pos =>
                have hir : i = (136011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136011
              case neg =>
                have hir : i = (136012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136012
            case neg =>
              by_cases h : i.val < 136014
              case pos =>
                have hir : i = (136013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136013
              case neg =>
                have hir : i = (136014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136014
    case neg =>
      by_cases h : i.val < 136027
      case pos =>
        by_cases h : i.val < 136021
        case pos =>
          by_cases h : i.val < 136018
          case pos =>
            by_cases h : i.val < 136016
            case pos =>
              have hir : i = (136015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136015
            case neg =>
              by_cases h : i.val < 136017
              case pos =>
                have hir : i = (136016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136016
              case neg =>
                have hir : i = (136017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136017
          case neg =>
            by_cases h : i.val < 136019
            case pos =>
              have hir : i = (136018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136018
            case neg =>
              by_cases h : i.val < 136020
              case pos =>
                have hir : i = (136019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136019
              case neg =>
                have hir : i = (136020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136020
        case neg =>
          by_cases h : i.val < 136024
          case pos =>
            by_cases h : i.val < 136022
            case pos =>
              have hir : i = (136021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136021
            case neg =>
              by_cases h : i.val < 136023
              case pos =>
                have hir : i = (136022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136022
              case neg =>
                have hir : i = (136023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136023
          case neg =>
            by_cases h : i.val < 136025
            case pos =>
              have hir : i = (136024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136024
            case neg =>
              by_cases h : i.val < 136026
              case pos =>
                have hir : i = (136025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136025
              case neg =>
                have hir : i = (136026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136026
      case neg =>
        by_cases h : i.val < 136033
        case pos =>
          by_cases h : i.val < 136030
          case pos =>
            by_cases h : i.val < 136028
            case pos =>
              have hir : i = (136027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136027
            case neg =>
              by_cases h : i.val < 136029
              case pos =>
                have hir : i = (136028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136028
              case neg =>
                have hir : i = (136029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136029
          case neg =>
            by_cases h : i.val < 136031
            case pos =>
              have hir : i = (136030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136030
            case neg =>
              by_cases h : i.val < 136032
              case pos =>
                have hir : i = (136031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136031
              case neg =>
                have hir : i = (136032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136032
        case neg =>
          by_cases h : i.val < 136036
          case pos =>
            by_cases h : i.val < 136034
            case pos =>
              have hir : i = (136033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136033
            case neg =>
              by_cases h : i.val < 136035
              case pos =>
                have hir : i = (136034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136034
              case neg =>
                have hir : i = (136035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136035
          case neg =>
            by_cases h : i.val < 136038
            case pos =>
              by_cases h : i.val < 136037
              case pos =>
                have hir : i = (136036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136036
              case neg =>
                have hir : i = (136037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136037
            case neg =>
              by_cases h : i.val < 136039
              case pos =>
                have hir : i = (136038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136038
              case neg =>
                have hir : i = (136039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I023

/-- The complete scalar relation interval [136040,136140). -/
theorem I024 (i : Fin 149155) (hlo : 136040 ≤ i.val) (hhi : i.val < 136140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 136090
  case pos =>
    by_cases h : i.val < 136065
    case pos =>
      by_cases h : i.val < 136052
      case pos =>
        by_cases h : i.val < 136046
        case pos =>
          by_cases h : i.val < 136043
          case pos =>
            by_cases h : i.val < 136041
            case pos =>
              have hir : i = (136040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136040
            case neg =>
              by_cases h : i.val < 136042
              case pos =>
                have hir : i = (136041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136041
              case neg =>
                have hir : i = (136042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136042
          case neg =>
            by_cases h : i.val < 136044
            case pos =>
              have hir : i = (136043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136043
            case neg =>
              by_cases h : i.val < 136045
              case pos =>
                have hir : i = (136044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136044
              case neg =>
                have hir : i = (136045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136045
        case neg =>
          by_cases h : i.val < 136049
          case pos =>
            by_cases h : i.val < 136047
            case pos =>
              have hir : i = (136046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136046
            case neg =>
              by_cases h : i.val < 136048
              case pos =>
                have hir : i = (136047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136047
              case neg =>
                have hir : i = (136048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136048
          case neg =>
            by_cases h : i.val < 136050
            case pos =>
              have hir : i = (136049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136049
            case neg =>
              by_cases h : i.val < 136051
              case pos =>
                have hir : i = (136050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136050
              case neg =>
                have hir : i = (136051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136051
      case neg =>
        by_cases h : i.val < 136058
        case pos =>
          by_cases h : i.val < 136055
          case pos =>
            by_cases h : i.val < 136053
            case pos =>
              have hir : i = (136052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136052
            case neg =>
              by_cases h : i.val < 136054
              case pos =>
                have hir : i = (136053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136053
              case neg =>
                have hir : i = (136054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136054
          case neg =>
            by_cases h : i.val < 136056
            case pos =>
              have hir : i = (136055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136055
            case neg =>
              by_cases h : i.val < 136057
              case pos =>
                have hir : i = (136056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136056
              case neg =>
                have hir : i = (136057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136057
        case neg =>
          by_cases h : i.val < 136061
          case pos =>
            by_cases h : i.val < 136059
            case pos =>
              have hir : i = (136058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136058
            case neg =>
              by_cases h : i.val < 136060
              case pos =>
                have hir : i = (136059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136059
              case neg =>
                have hir : i = (136060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136060
          case neg =>
            by_cases h : i.val < 136063
            case pos =>
              by_cases h : i.val < 136062
              case pos =>
                have hir : i = (136061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136061
              case neg =>
                have hir : i = (136062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136062
            case neg =>
              by_cases h : i.val < 136064
              case pos =>
                have hir : i = (136063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136063
              case neg =>
                have hir : i = (136064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136064
    case neg =>
      by_cases h : i.val < 136077
      case pos =>
        by_cases h : i.val < 136071
        case pos =>
          by_cases h : i.val < 136068
          case pos =>
            by_cases h : i.val < 136066
            case pos =>
              have hir : i = (136065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136065
            case neg =>
              by_cases h : i.val < 136067
              case pos =>
                have hir : i = (136066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136066
              case neg =>
                have hir : i = (136067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136067
          case neg =>
            by_cases h : i.val < 136069
            case pos =>
              have hir : i = (136068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136068
            case neg =>
              by_cases h : i.val < 136070
              case pos =>
                have hir : i = (136069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136069
              case neg =>
                have hir : i = (136070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136070
        case neg =>
          by_cases h : i.val < 136074
          case pos =>
            by_cases h : i.val < 136072
            case pos =>
              have hir : i = (136071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136071
            case neg =>
              by_cases h : i.val < 136073
              case pos =>
                have hir : i = (136072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136072
              case neg =>
                have hir : i = (136073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136073
          case neg =>
            by_cases h : i.val < 136075
            case pos =>
              have hir : i = (136074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136074
            case neg =>
              by_cases h : i.val < 136076
              case pos =>
                have hir : i = (136075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136075
              case neg =>
                have hir : i = (136076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136076
      case neg =>
        by_cases h : i.val < 136083
        case pos =>
          by_cases h : i.val < 136080
          case pos =>
            by_cases h : i.val < 136078
            case pos =>
              have hir : i = (136077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136077
            case neg =>
              by_cases h : i.val < 136079
              case pos =>
                have hir : i = (136078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136078
              case neg =>
                have hir : i = (136079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136079
          case neg =>
            by_cases h : i.val < 136081
            case pos =>
              have hir : i = (136080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136080
            case neg =>
              by_cases h : i.val < 136082
              case pos =>
                have hir : i = (136081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136081
              case neg =>
                have hir : i = (136082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136082
        case neg =>
          by_cases h : i.val < 136086
          case pos =>
            by_cases h : i.val < 136084
            case pos =>
              have hir : i = (136083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136083
            case neg =>
              by_cases h : i.val < 136085
              case pos =>
                have hir : i = (136084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136084
              case neg =>
                have hir : i = (136085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136085
          case neg =>
            by_cases h : i.val < 136088
            case pos =>
              by_cases h : i.val < 136087
              case pos =>
                have hir : i = (136086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136086
              case neg =>
                have hir : i = (136087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136087
            case neg =>
              by_cases h : i.val < 136089
              case pos =>
                have hir : i = (136088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136088
              case neg =>
                have hir : i = (136089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136089
  case neg =>
    by_cases h : i.val < 136115
    case pos =>
      by_cases h : i.val < 136102
      case pos =>
        by_cases h : i.val < 136096
        case pos =>
          by_cases h : i.val < 136093
          case pos =>
            by_cases h : i.val < 136091
            case pos =>
              have hir : i = (136090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136090
            case neg =>
              by_cases h : i.val < 136092
              case pos =>
                have hir : i = (136091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136091
              case neg =>
                have hir : i = (136092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136092
          case neg =>
            by_cases h : i.val < 136094
            case pos =>
              have hir : i = (136093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136093
            case neg =>
              by_cases h : i.val < 136095
              case pos =>
                have hir : i = (136094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136094
              case neg =>
                have hir : i = (136095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136095
        case neg =>
          by_cases h : i.val < 136099
          case pos =>
            by_cases h : i.val < 136097
            case pos =>
              have hir : i = (136096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136096
            case neg =>
              by_cases h : i.val < 136098
              case pos =>
                have hir : i = (136097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136097
              case neg =>
                have hir : i = (136098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136098
          case neg =>
            by_cases h : i.val < 136100
            case pos =>
              have hir : i = (136099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136099
            case neg =>
              by_cases h : i.val < 136101
              case pos =>
                have hir : i = (136100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136100
              case neg =>
                have hir : i = (136101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136101
      case neg =>
        by_cases h : i.val < 136108
        case pos =>
          by_cases h : i.val < 136105
          case pos =>
            by_cases h : i.val < 136103
            case pos =>
              have hir : i = (136102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136102
            case neg =>
              by_cases h : i.val < 136104
              case pos =>
                have hir : i = (136103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136103
              case neg =>
                have hir : i = (136104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136104
          case neg =>
            by_cases h : i.val < 136106
            case pos =>
              have hir : i = (136105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136105
            case neg =>
              by_cases h : i.val < 136107
              case pos =>
                have hir : i = (136106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136106
              case neg =>
                have hir : i = (136107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136107
        case neg =>
          by_cases h : i.val < 136111
          case pos =>
            by_cases h : i.val < 136109
            case pos =>
              have hir : i = (136108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136108
            case neg =>
              by_cases h : i.val < 136110
              case pos =>
                have hir : i = (136109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136109
              case neg =>
                have hir : i = (136110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136110
          case neg =>
            by_cases h : i.val < 136113
            case pos =>
              by_cases h : i.val < 136112
              case pos =>
                have hir : i = (136111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136111
              case neg =>
                have hir : i = (136112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136112
            case neg =>
              by_cases h : i.val < 136114
              case pos =>
                have hir : i = (136113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136113
              case neg =>
                have hir : i = (136114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136114
    case neg =>
      by_cases h : i.val < 136127
      case pos =>
        by_cases h : i.val < 136121
        case pos =>
          by_cases h : i.val < 136118
          case pos =>
            by_cases h : i.val < 136116
            case pos =>
              have hir : i = (136115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136115
            case neg =>
              by_cases h : i.val < 136117
              case pos =>
                have hir : i = (136116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136116
              case neg =>
                have hir : i = (136117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136117
          case neg =>
            by_cases h : i.val < 136119
            case pos =>
              have hir : i = (136118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136118
            case neg =>
              by_cases h : i.val < 136120
              case pos =>
                have hir : i = (136119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136119
              case neg =>
                have hir : i = (136120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136120
        case neg =>
          by_cases h : i.val < 136124
          case pos =>
            by_cases h : i.val < 136122
            case pos =>
              have hir : i = (136121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136121
            case neg =>
              by_cases h : i.val < 136123
              case pos =>
                have hir : i = (136122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136122
              case neg =>
                have hir : i = (136123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136123
          case neg =>
            by_cases h : i.val < 136125
            case pos =>
              have hir : i = (136124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136124
            case neg =>
              by_cases h : i.val < 136126
              case pos =>
                have hir : i = (136125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136125
              case neg =>
                have hir : i = (136126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136126
      case neg =>
        by_cases h : i.val < 136133
        case pos =>
          by_cases h : i.val < 136130
          case pos =>
            by_cases h : i.val < 136128
            case pos =>
              have hir : i = (136127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136127
            case neg =>
              by_cases h : i.val < 136129
              case pos =>
                have hir : i = (136128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136128
              case neg =>
                have hir : i = (136129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136129
          case neg =>
            by_cases h : i.val < 136131
            case pos =>
              have hir : i = (136130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136130
            case neg =>
              by_cases h : i.val < 136132
              case pos =>
                have hir : i = (136131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136131
              case neg =>
                have hir : i = (136132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136132
        case neg =>
          by_cases h : i.val < 136136
          case pos =>
            by_cases h : i.val < 136134
            case pos =>
              have hir : i = (136133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136133
            case neg =>
              by_cases h : i.val < 136135
              case pos =>
                have hir : i = (136134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136134
              case neg =>
                have hir : i = (136135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136135
          case neg =>
            by_cases h : i.val < 136138
            case pos =>
              by_cases h : i.val < 136137
              case pos =>
                have hir : i = (136136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136136
              case neg =>
                have hir : i = (136137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136137
            case neg =>
              by_cases h : i.val < 136139
              case pos =>
                have hir : i = (136138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136138
              case neg =>
                have hir : i = (136139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I024

/-- The complete scalar relation interval [136140,136240). -/
theorem I025 (i : Fin 149155) (hlo : 136140 ≤ i.val) (hhi : i.val < 136240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 136190
  case pos =>
    by_cases h : i.val < 136165
    case pos =>
      by_cases h : i.val < 136152
      case pos =>
        by_cases h : i.val < 136146
        case pos =>
          by_cases h : i.val < 136143
          case pos =>
            by_cases h : i.val < 136141
            case pos =>
              have hir : i = (136140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136140
            case neg =>
              by_cases h : i.val < 136142
              case pos =>
                have hir : i = (136141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136141
              case neg =>
                have hir : i = (136142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136142
          case neg =>
            by_cases h : i.val < 136144
            case pos =>
              have hir : i = (136143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136143
            case neg =>
              by_cases h : i.val < 136145
              case pos =>
                have hir : i = (136144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136144
              case neg =>
                have hir : i = (136145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136145
        case neg =>
          by_cases h : i.val < 136149
          case pos =>
            by_cases h : i.val < 136147
            case pos =>
              have hir : i = (136146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136146
            case neg =>
              by_cases h : i.val < 136148
              case pos =>
                have hir : i = (136147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136147
              case neg =>
                have hir : i = (136148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136148
          case neg =>
            by_cases h : i.val < 136150
            case pos =>
              have hir : i = (136149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136149
            case neg =>
              by_cases h : i.val < 136151
              case pos =>
                have hir : i = (136150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136150
              case neg =>
                have hir : i = (136151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136151
      case neg =>
        by_cases h : i.val < 136158
        case pos =>
          by_cases h : i.val < 136155
          case pos =>
            by_cases h : i.val < 136153
            case pos =>
              have hir : i = (136152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136152
            case neg =>
              by_cases h : i.val < 136154
              case pos =>
                have hir : i = (136153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136153
              case neg =>
                have hir : i = (136154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136154
          case neg =>
            by_cases h : i.val < 136156
            case pos =>
              have hir : i = (136155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136155
            case neg =>
              by_cases h : i.val < 136157
              case pos =>
                have hir : i = (136156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136156
              case neg =>
                have hir : i = (136157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136157
        case neg =>
          by_cases h : i.val < 136161
          case pos =>
            by_cases h : i.val < 136159
            case pos =>
              have hir : i = (136158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136158
            case neg =>
              by_cases h : i.val < 136160
              case pos =>
                have hir : i = (136159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136159
              case neg =>
                have hir : i = (136160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136160
          case neg =>
            by_cases h : i.val < 136163
            case pos =>
              by_cases h : i.val < 136162
              case pos =>
                have hir : i = (136161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136161
              case neg =>
                have hir : i = (136162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136162
            case neg =>
              by_cases h : i.val < 136164
              case pos =>
                have hir : i = (136163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136163
              case neg =>
                have hir : i = (136164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136164
    case neg =>
      by_cases h : i.val < 136177
      case pos =>
        by_cases h : i.val < 136171
        case pos =>
          by_cases h : i.val < 136168
          case pos =>
            by_cases h : i.val < 136166
            case pos =>
              have hir : i = (136165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136165
            case neg =>
              by_cases h : i.val < 136167
              case pos =>
                have hir : i = (136166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136166
              case neg =>
                have hir : i = (136167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136167
          case neg =>
            by_cases h : i.val < 136169
            case pos =>
              have hir : i = (136168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136168
            case neg =>
              by_cases h : i.val < 136170
              case pos =>
                have hir : i = (136169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136169
              case neg =>
                have hir : i = (136170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136170
        case neg =>
          by_cases h : i.val < 136174
          case pos =>
            by_cases h : i.val < 136172
            case pos =>
              have hir : i = (136171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136171
            case neg =>
              by_cases h : i.val < 136173
              case pos =>
                have hir : i = (136172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136172
              case neg =>
                have hir : i = (136173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136173
          case neg =>
            by_cases h : i.val < 136175
            case pos =>
              have hir : i = (136174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136174
            case neg =>
              by_cases h : i.val < 136176
              case pos =>
                have hir : i = (136175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136175
              case neg =>
                have hir : i = (136176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136176
      case neg =>
        by_cases h : i.val < 136183
        case pos =>
          by_cases h : i.val < 136180
          case pos =>
            by_cases h : i.val < 136178
            case pos =>
              have hir : i = (136177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136177
            case neg =>
              by_cases h : i.val < 136179
              case pos =>
                have hir : i = (136178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136178
              case neg =>
                have hir : i = (136179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136179
          case neg =>
            by_cases h : i.val < 136181
            case pos =>
              have hir : i = (136180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136180
            case neg =>
              by_cases h : i.val < 136182
              case pos =>
                have hir : i = (136181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136181
              case neg =>
                have hir : i = (136182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136182
        case neg =>
          by_cases h : i.val < 136186
          case pos =>
            by_cases h : i.val < 136184
            case pos =>
              have hir : i = (136183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136183
            case neg =>
              by_cases h : i.val < 136185
              case pos =>
                have hir : i = (136184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136184
              case neg =>
                have hir : i = (136185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136185
          case neg =>
            by_cases h : i.val < 136188
            case pos =>
              by_cases h : i.val < 136187
              case pos =>
                have hir : i = (136186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136186
              case neg =>
                have hir : i = (136187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136187
            case neg =>
              by_cases h : i.val < 136189
              case pos =>
                have hir : i = (136188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136188
              case neg =>
                have hir : i = (136189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136189
  case neg =>
    by_cases h : i.val < 136215
    case pos =>
      by_cases h : i.val < 136202
      case pos =>
        by_cases h : i.val < 136196
        case pos =>
          by_cases h : i.val < 136193
          case pos =>
            by_cases h : i.val < 136191
            case pos =>
              have hir : i = (136190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136190
            case neg =>
              by_cases h : i.val < 136192
              case pos =>
                have hir : i = (136191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136191
              case neg =>
                have hir : i = (136192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136192
          case neg =>
            by_cases h : i.val < 136194
            case pos =>
              have hir : i = (136193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136193
            case neg =>
              by_cases h : i.val < 136195
              case pos =>
                have hir : i = (136194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136194
              case neg =>
                have hir : i = (136195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136195
        case neg =>
          by_cases h : i.val < 136199
          case pos =>
            by_cases h : i.val < 136197
            case pos =>
              have hir : i = (136196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136196
            case neg =>
              by_cases h : i.val < 136198
              case pos =>
                have hir : i = (136197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136197
              case neg =>
                have hir : i = (136198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136198
          case neg =>
            by_cases h : i.val < 136200
            case pos =>
              have hir : i = (136199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136199
            case neg =>
              by_cases h : i.val < 136201
              case pos =>
                have hir : i = (136200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136200
              case neg =>
                have hir : i = (136201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136201
      case neg =>
        by_cases h : i.val < 136208
        case pos =>
          by_cases h : i.val < 136205
          case pos =>
            by_cases h : i.val < 136203
            case pos =>
              have hir : i = (136202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136202
            case neg =>
              by_cases h : i.val < 136204
              case pos =>
                have hir : i = (136203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136203
              case neg =>
                have hir : i = (136204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136204
          case neg =>
            by_cases h : i.val < 136206
            case pos =>
              have hir : i = (136205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136205
            case neg =>
              by_cases h : i.val < 136207
              case pos =>
                have hir : i = (136206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136206
              case neg =>
                have hir : i = (136207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136207
        case neg =>
          by_cases h : i.val < 136211
          case pos =>
            by_cases h : i.val < 136209
            case pos =>
              have hir : i = (136208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136208
            case neg =>
              by_cases h : i.val < 136210
              case pos =>
                have hir : i = (136209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136209
              case neg =>
                have hir : i = (136210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136210
          case neg =>
            by_cases h : i.val < 136213
            case pos =>
              by_cases h : i.val < 136212
              case pos =>
                have hir : i = (136211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136211
              case neg =>
                have hir : i = (136212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136212
            case neg =>
              by_cases h : i.val < 136214
              case pos =>
                have hir : i = (136213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136213
              case neg =>
                have hir : i = (136214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136214
    case neg =>
      by_cases h : i.val < 136227
      case pos =>
        by_cases h : i.val < 136221
        case pos =>
          by_cases h : i.val < 136218
          case pos =>
            by_cases h : i.val < 136216
            case pos =>
              have hir : i = (136215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136215
            case neg =>
              by_cases h : i.val < 136217
              case pos =>
                have hir : i = (136216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136216
              case neg =>
                have hir : i = (136217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136217
          case neg =>
            by_cases h : i.val < 136219
            case pos =>
              have hir : i = (136218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136218
            case neg =>
              by_cases h : i.val < 136220
              case pos =>
                have hir : i = (136219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136219
              case neg =>
                have hir : i = (136220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136220
        case neg =>
          by_cases h : i.val < 136224
          case pos =>
            by_cases h : i.val < 136222
            case pos =>
              have hir : i = (136221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136221
            case neg =>
              by_cases h : i.val < 136223
              case pos =>
                have hir : i = (136222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136222
              case neg =>
                have hir : i = (136223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136223
          case neg =>
            by_cases h : i.val < 136225
            case pos =>
              have hir : i = (136224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136224
            case neg =>
              by_cases h : i.val < 136226
              case pos =>
                have hir : i = (136225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136225
              case neg =>
                have hir : i = (136226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136226
      case neg =>
        by_cases h : i.val < 136233
        case pos =>
          by_cases h : i.val < 136230
          case pos =>
            by_cases h : i.val < 136228
            case pos =>
              have hir : i = (136227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136227
            case neg =>
              by_cases h : i.val < 136229
              case pos =>
                have hir : i = (136228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136228
              case neg =>
                have hir : i = (136229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136229
          case neg =>
            by_cases h : i.val < 136231
            case pos =>
              have hir : i = (136230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136230
            case neg =>
              by_cases h : i.val < 136232
              case pos =>
                have hir : i = (136231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136231
              case neg =>
                have hir : i = (136232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136232
        case neg =>
          by_cases h : i.val < 136236
          case pos =>
            by_cases h : i.val < 136234
            case pos =>
              have hir : i = (136233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136233
            case neg =>
              by_cases h : i.val < 136235
              case pos =>
                have hir : i = (136234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136234
              case neg =>
                have hir : i = (136235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136235
          case neg =>
            by_cases h : i.val < 136238
            case pos =>
              by_cases h : i.val < 136237
              case pos =>
                have hir : i = (136236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136236
              case neg =>
                have hir : i = (136237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136237
            case neg =>
              by_cases h : i.val < 136239
              case pos =>
                have hir : i = (136238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136238
              case neg =>
                have hir : i = (136239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I025

/-- The complete scalar relation interval [136240,136340). -/
theorem I026 (i : Fin 149155) (hlo : 136240 ≤ i.val) (hhi : i.val < 136340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 136290
  case pos =>
    by_cases h : i.val < 136265
    case pos =>
      by_cases h : i.val < 136252
      case pos =>
        by_cases h : i.val < 136246
        case pos =>
          by_cases h : i.val < 136243
          case pos =>
            by_cases h : i.val < 136241
            case pos =>
              have hir : i = (136240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136240
            case neg =>
              by_cases h : i.val < 136242
              case pos =>
                have hir : i = (136241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136241
              case neg =>
                have hir : i = (136242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136242
          case neg =>
            by_cases h : i.val < 136244
            case pos =>
              have hir : i = (136243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136243
            case neg =>
              by_cases h : i.val < 136245
              case pos =>
                have hir : i = (136244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136244
              case neg =>
                have hir : i = (136245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136245
        case neg =>
          by_cases h : i.val < 136249
          case pos =>
            by_cases h : i.val < 136247
            case pos =>
              have hir : i = (136246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136246
            case neg =>
              by_cases h : i.val < 136248
              case pos =>
                have hir : i = (136247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136247
              case neg =>
                have hir : i = (136248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136248
          case neg =>
            by_cases h : i.val < 136250
            case pos =>
              have hir : i = (136249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136249
            case neg =>
              by_cases h : i.val < 136251
              case pos =>
                have hir : i = (136250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136250
              case neg =>
                have hir : i = (136251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136251
      case neg =>
        by_cases h : i.val < 136258
        case pos =>
          by_cases h : i.val < 136255
          case pos =>
            by_cases h : i.val < 136253
            case pos =>
              have hir : i = (136252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136252
            case neg =>
              by_cases h : i.val < 136254
              case pos =>
                have hir : i = (136253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136253
              case neg =>
                have hir : i = (136254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136254
          case neg =>
            by_cases h : i.val < 136256
            case pos =>
              have hir : i = (136255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136255
            case neg =>
              by_cases h : i.val < 136257
              case pos =>
                have hir : i = (136256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136256
              case neg =>
                have hir : i = (136257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136257
        case neg =>
          by_cases h : i.val < 136261
          case pos =>
            by_cases h : i.val < 136259
            case pos =>
              have hir : i = (136258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136258
            case neg =>
              by_cases h : i.val < 136260
              case pos =>
                have hir : i = (136259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136259
              case neg =>
                have hir : i = (136260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136260
          case neg =>
            by_cases h : i.val < 136263
            case pos =>
              by_cases h : i.val < 136262
              case pos =>
                have hir : i = (136261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136261
              case neg =>
                have hir : i = (136262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136262
            case neg =>
              by_cases h : i.val < 136264
              case pos =>
                have hir : i = (136263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136263
              case neg =>
                have hir : i = (136264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136264
    case neg =>
      by_cases h : i.val < 136277
      case pos =>
        by_cases h : i.val < 136271
        case pos =>
          by_cases h : i.val < 136268
          case pos =>
            by_cases h : i.val < 136266
            case pos =>
              have hir : i = (136265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136265
            case neg =>
              by_cases h : i.val < 136267
              case pos =>
                have hir : i = (136266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136266
              case neg =>
                have hir : i = (136267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136267
          case neg =>
            by_cases h : i.val < 136269
            case pos =>
              have hir : i = (136268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136268
            case neg =>
              by_cases h : i.val < 136270
              case pos =>
                have hir : i = (136269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136269
              case neg =>
                have hir : i = (136270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136270
        case neg =>
          by_cases h : i.val < 136274
          case pos =>
            by_cases h : i.val < 136272
            case pos =>
              have hir : i = (136271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136271
            case neg =>
              by_cases h : i.val < 136273
              case pos =>
                have hir : i = (136272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136272
              case neg =>
                have hir : i = (136273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136273
          case neg =>
            by_cases h : i.val < 136275
            case pos =>
              have hir : i = (136274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136274
            case neg =>
              by_cases h : i.val < 136276
              case pos =>
                have hir : i = (136275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136275
              case neg =>
                have hir : i = (136276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136276
      case neg =>
        by_cases h : i.val < 136283
        case pos =>
          by_cases h : i.val < 136280
          case pos =>
            by_cases h : i.val < 136278
            case pos =>
              have hir : i = (136277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136277
            case neg =>
              by_cases h : i.val < 136279
              case pos =>
                have hir : i = (136278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136278
              case neg =>
                have hir : i = (136279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136279
          case neg =>
            by_cases h : i.val < 136281
            case pos =>
              have hir : i = (136280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136280
            case neg =>
              by_cases h : i.val < 136282
              case pos =>
                have hir : i = (136281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136281
              case neg =>
                have hir : i = (136282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136282
        case neg =>
          by_cases h : i.val < 136286
          case pos =>
            by_cases h : i.val < 136284
            case pos =>
              have hir : i = (136283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136283
            case neg =>
              by_cases h : i.val < 136285
              case pos =>
                have hir : i = (136284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136284
              case neg =>
                have hir : i = (136285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136285
          case neg =>
            by_cases h : i.val < 136288
            case pos =>
              by_cases h : i.val < 136287
              case pos =>
                have hir : i = (136286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136286
              case neg =>
                have hir : i = (136287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136287
            case neg =>
              by_cases h : i.val < 136289
              case pos =>
                have hir : i = (136288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136288
              case neg =>
                have hir : i = (136289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136289
  case neg =>
    by_cases h : i.val < 136315
    case pos =>
      by_cases h : i.val < 136302
      case pos =>
        by_cases h : i.val < 136296
        case pos =>
          by_cases h : i.val < 136293
          case pos =>
            by_cases h : i.val < 136291
            case pos =>
              have hir : i = (136290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136290
            case neg =>
              by_cases h : i.val < 136292
              case pos =>
                have hir : i = (136291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136291
              case neg =>
                have hir : i = (136292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136292
          case neg =>
            by_cases h : i.val < 136294
            case pos =>
              have hir : i = (136293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136293
            case neg =>
              by_cases h : i.val < 136295
              case pos =>
                have hir : i = (136294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136294
              case neg =>
                have hir : i = (136295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136295
        case neg =>
          by_cases h : i.val < 136299
          case pos =>
            by_cases h : i.val < 136297
            case pos =>
              have hir : i = (136296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136296
            case neg =>
              by_cases h : i.val < 136298
              case pos =>
                have hir : i = (136297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136297
              case neg =>
                have hir : i = (136298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136298
          case neg =>
            by_cases h : i.val < 136300
            case pos =>
              have hir : i = (136299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136299
            case neg =>
              by_cases h : i.val < 136301
              case pos =>
                have hir : i = (136300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136300
              case neg =>
                have hir : i = (136301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136301
      case neg =>
        by_cases h : i.val < 136308
        case pos =>
          by_cases h : i.val < 136305
          case pos =>
            by_cases h : i.val < 136303
            case pos =>
              have hir : i = (136302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136302
            case neg =>
              by_cases h : i.val < 136304
              case pos =>
                have hir : i = (136303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136303
              case neg =>
                have hir : i = (136304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136304
          case neg =>
            by_cases h : i.val < 136306
            case pos =>
              have hir : i = (136305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136305
            case neg =>
              by_cases h : i.val < 136307
              case pos =>
                have hir : i = (136306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136306
              case neg =>
                have hir : i = (136307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136307
        case neg =>
          by_cases h : i.val < 136311
          case pos =>
            by_cases h : i.val < 136309
            case pos =>
              have hir : i = (136308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136308
            case neg =>
              by_cases h : i.val < 136310
              case pos =>
                have hir : i = (136309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136309
              case neg =>
                have hir : i = (136310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136310
          case neg =>
            by_cases h : i.val < 136313
            case pos =>
              by_cases h : i.val < 136312
              case pos =>
                have hir : i = (136311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136311
              case neg =>
                have hir : i = (136312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136312
            case neg =>
              by_cases h : i.val < 136314
              case pos =>
                have hir : i = (136313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136313
              case neg =>
                have hir : i = (136314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136314
    case neg =>
      by_cases h : i.val < 136327
      case pos =>
        by_cases h : i.val < 136321
        case pos =>
          by_cases h : i.val < 136318
          case pos =>
            by_cases h : i.val < 136316
            case pos =>
              have hir : i = (136315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136315
            case neg =>
              by_cases h : i.val < 136317
              case pos =>
                have hir : i = (136316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136316
              case neg =>
                have hir : i = (136317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136317
          case neg =>
            by_cases h : i.val < 136319
            case pos =>
              have hir : i = (136318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136318
            case neg =>
              by_cases h : i.val < 136320
              case pos =>
                have hir : i = (136319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136319
              case neg =>
                have hir : i = (136320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136320
        case neg =>
          by_cases h : i.val < 136324
          case pos =>
            by_cases h : i.val < 136322
            case pos =>
              have hir : i = (136321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136321
            case neg =>
              by_cases h : i.val < 136323
              case pos =>
                have hir : i = (136322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136322
              case neg =>
                have hir : i = (136323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136323
          case neg =>
            by_cases h : i.val < 136325
            case pos =>
              have hir : i = (136324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136324
            case neg =>
              by_cases h : i.val < 136326
              case pos =>
                have hir : i = (136325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136325
              case neg =>
                have hir : i = (136326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136326
      case neg =>
        by_cases h : i.val < 136333
        case pos =>
          by_cases h : i.val < 136330
          case pos =>
            by_cases h : i.val < 136328
            case pos =>
              have hir : i = (136327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136327
            case neg =>
              by_cases h : i.val < 136329
              case pos =>
                have hir : i = (136328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136328
              case neg =>
                have hir : i = (136329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136329
          case neg =>
            by_cases h : i.val < 136331
            case pos =>
              have hir : i = (136330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136330
            case neg =>
              by_cases h : i.val < 136332
              case pos =>
                have hir : i = (136331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136331
              case neg =>
                have hir : i = (136332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136332
        case neg =>
          by_cases h : i.val < 136336
          case pos =>
            by_cases h : i.val < 136334
            case pos =>
              have hir : i = (136333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136333
            case neg =>
              by_cases h : i.val < 136335
              case pos =>
                have hir : i = (136334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136334
              case neg =>
                have hir : i = (136335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136335
          case neg =>
            by_cases h : i.val < 136338
            case pos =>
              by_cases h : i.val < 136337
              case pos =>
                have hir : i = (136336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136336
              case neg =>
                have hir : i = (136337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136337
            case neg =>
              by_cases h : i.val < 136339
              case pos =>
                have hir : i = (136338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136338
              case neg =>
                have hir : i = (136339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I026

/-- The complete scalar relation interval [136340,136440). -/
theorem I027 (i : Fin 149155) (hlo : 136340 ≤ i.val) (hhi : i.val < 136440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 136390
  case pos =>
    by_cases h : i.val < 136365
    case pos =>
      by_cases h : i.val < 136352
      case pos =>
        by_cases h : i.val < 136346
        case pos =>
          by_cases h : i.val < 136343
          case pos =>
            by_cases h : i.val < 136341
            case pos =>
              have hir : i = (136340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136340
            case neg =>
              by_cases h : i.val < 136342
              case pos =>
                have hir : i = (136341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136341
              case neg =>
                have hir : i = (136342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136342
          case neg =>
            by_cases h : i.val < 136344
            case pos =>
              have hir : i = (136343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136343
            case neg =>
              by_cases h : i.val < 136345
              case pos =>
                have hir : i = (136344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136344
              case neg =>
                have hir : i = (136345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136345
        case neg =>
          by_cases h : i.val < 136349
          case pos =>
            by_cases h : i.val < 136347
            case pos =>
              have hir : i = (136346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136346
            case neg =>
              by_cases h : i.val < 136348
              case pos =>
                have hir : i = (136347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136347
              case neg =>
                have hir : i = (136348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136348
          case neg =>
            by_cases h : i.val < 136350
            case pos =>
              have hir : i = (136349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136349
            case neg =>
              by_cases h : i.val < 136351
              case pos =>
                have hir : i = (136350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136350
              case neg =>
                have hir : i = (136351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136351
      case neg =>
        by_cases h : i.val < 136358
        case pos =>
          by_cases h : i.val < 136355
          case pos =>
            by_cases h : i.val < 136353
            case pos =>
              have hir : i = (136352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136352
            case neg =>
              by_cases h : i.val < 136354
              case pos =>
                have hir : i = (136353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136353
              case neg =>
                have hir : i = (136354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136354
          case neg =>
            by_cases h : i.val < 136356
            case pos =>
              have hir : i = (136355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136355
            case neg =>
              by_cases h : i.val < 136357
              case pos =>
                have hir : i = (136356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136356
              case neg =>
                have hir : i = (136357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136357
        case neg =>
          by_cases h : i.val < 136361
          case pos =>
            by_cases h : i.val < 136359
            case pos =>
              have hir : i = (136358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136358
            case neg =>
              by_cases h : i.val < 136360
              case pos =>
                have hir : i = (136359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136359
              case neg =>
                have hir : i = (136360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136360
          case neg =>
            by_cases h : i.val < 136363
            case pos =>
              by_cases h : i.val < 136362
              case pos =>
                have hir : i = (136361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136361
              case neg =>
                have hir : i = (136362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136362
            case neg =>
              by_cases h : i.val < 136364
              case pos =>
                have hir : i = (136363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136363
              case neg =>
                have hir : i = (136364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136364
    case neg =>
      by_cases h : i.val < 136377
      case pos =>
        by_cases h : i.val < 136371
        case pos =>
          by_cases h : i.val < 136368
          case pos =>
            by_cases h : i.val < 136366
            case pos =>
              have hir : i = (136365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136365
            case neg =>
              by_cases h : i.val < 136367
              case pos =>
                have hir : i = (136366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136366
              case neg =>
                have hir : i = (136367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136367
          case neg =>
            by_cases h : i.val < 136369
            case pos =>
              have hir : i = (136368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136368
            case neg =>
              by_cases h : i.val < 136370
              case pos =>
                have hir : i = (136369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136369
              case neg =>
                have hir : i = (136370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136370
        case neg =>
          by_cases h : i.val < 136374
          case pos =>
            by_cases h : i.val < 136372
            case pos =>
              have hir : i = (136371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136371
            case neg =>
              by_cases h : i.val < 136373
              case pos =>
                have hir : i = (136372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136372
              case neg =>
                have hir : i = (136373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136373
          case neg =>
            by_cases h : i.val < 136375
            case pos =>
              have hir : i = (136374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136374
            case neg =>
              by_cases h : i.val < 136376
              case pos =>
                have hir : i = (136375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136375
              case neg =>
                have hir : i = (136376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136376
      case neg =>
        by_cases h : i.val < 136383
        case pos =>
          by_cases h : i.val < 136380
          case pos =>
            by_cases h : i.val < 136378
            case pos =>
              have hir : i = (136377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136377
            case neg =>
              by_cases h : i.val < 136379
              case pos =>
                have hir : i = (136378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136378
              case neg =>
                have hir : i = (136379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136379
          case neg =>
            by_cases h : i.val < 136381
            case pos =>
              have hir : i = (136380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136380
            case neg =>
              by_cases h : i.val < 136382
              case pos =>
                have hir : i = (136381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136381
              case neg =>
                have hir : i = (136382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136382
        case neg =>
          by_cases h : i.val < 136386
          case pos =>
            by_cases h : i.val < 136384
            case pos =>
              have hir : i = (136383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136383
            case neg =>
              by_cases h : i.val < 136385
              case pos =>
                have hir : i = (136384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136384
              case neg =>
                have hir : i = (136385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136385
          case neg =>
            by_cases h : i.val < 136388
            case pos =>
              by_cases h : i.val < 136387
              case pos =>
                have hir : i = (136386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136386
              case neg =>
                have hir : i = (136387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136387
            case neg =>
              by_cases h : i.val < 136389
              case pos =>
                have hir : i = (136388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136388
              case neg =>
                have hir : i = (136389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136389
  case neg =>
    by_cases h : i.val < 136415
    case pos =>
      by_cases h : i.val < 136402
      case pos =>
        by_cases h : i.val < 136396
        case pos =>
          by_cases h : i.val < 136393
          case pos =>
            by_cases h : i.val < 136391
            case pos =>
              have hir : i = (136390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136390
            case neg =>
              by_cases h : i.val < 136392
              case pos =>
                have hir : i = (136391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136391
              case neg =>
                have hir : i = (136392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136392
          case neg =>
            by_cases h : i.val < 136394
            case pos =>
              have hir : i = (136393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136393
            case neg =>
              by_cases h : i.val < 136395
              case pos =>
                have hir : i = (136394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136394
              case neg =>
                have hir : i = (136395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136395
        case neg =>
          by_cases h : i.val < 136399
          case pos =>
            by_cases h : i.val < 136397
            case pos =>
              have hir : i = (136396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136396
            case neg =>
              by_cases h : i.val < 136398
              case pos =>
                have hir : i = (136397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136397
              case neg =>
                have hir : i = (136398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136398
          case neg =>
            by_cases h : i.val < 136400
            case pos =>
              have hir : i = (136399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136399
            case neg =>
              by_cases h : i.val < 136401
              case pos =>
                have hir : i = (136400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136400
              case neg =>
                have hir : i = (136401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136401
      case neg =>
        by_cases h : i.val < 136408
        case pos =>
          by_cases h : i.val < 136405
          case pos =>
            by_cases h : i.val < 136403
            case pos =>
              have hir : i = (136402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136402
            case neg =>
              by_cases h : i.val < 136404
              case pos =>
                have hir : i = (136403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136403
              case neg =>
                have hir : i = (136404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136404
          case neg =>
            by_cases h : i.val < 136406
            case pos =>
              have hir : i = (136405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136405
            case neg =>
              by_cases h : i.val < 136407
              case pos =>
                have hir : i = (136406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136406
              case neg =>
                have hir : i = (136407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136407
        case neg =>
          by_cases h : i.val < 136411
          case pos =>
            by_cases h : i.val < 136409
            case pos =>
              have hir : i = (136408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136408
            case neg =>
              by_cases h : i.val < 136410
              case pos =>
                have hir : i = (136409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136409
              case neg =>
                have hir : i = (136410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136410
          case neg =>
            by_cases h : i.val < 136413
            case pos =>
              by_cases h : i.val < 136412
              case pos =>
                have hir : i = (136411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136411
              case neg =>
                have hir : i = (136412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136412
            case neg =>
              by_cases h : i.val < 136414
              case pos =>
                have hir : i = (136413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136413
              case neg =>
                have hir : i = (136414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136414
    case neg =>
      by_cases h : i.val < 136427
      case pos =>
        by_cases h : i.val < 136421
        case pos =>
          by_cases h : i.val < 136418
          case pos =>
            by_cases h : i.val < 136416
            case pos =>
              have hir : i = (136415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136415
            case neg =>
              by_cases h : i.val < 136417
              case pos =>
                have hir : i = (136416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136416
              case neg =>
                have hir : i = (136417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136417
          case neg =>
            by_cases h : i.val < 136419
            case pos =>
              have hir : i = (136418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136418
            case neg =>
              by_cases h : i.val < 136420
              case pos =>
                have hir : i = (136419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136419
              case neg =>
                have hir : i = (136420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136420
        case neg =>
          by_cases h : i.val < 136424
          case pos =>
            by_cases h : i.val < 136422
            case pos =>
              have hir : i = (136421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136421
            case neg =>
              by_cases h : i.val < 136423
              case pos =>
                have hir : i = (136422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136422
              case neg =>
                have hir : i = (136423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136423
          case neg =>
            by_cases h : i.val < 136425
            case pos =>
              have hir : i = (136424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136424
            case neg =>
              by_cases h : i.val < 136426
              case pos =>
                have hir : i = (136425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136425
              case neg =>
                have hir : i = (136426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136426
      case neg =>
        by_cases h : i.val < 136433
        case pos =>
          by_cases h : i.val < 136430
          case pos =>
            by_cases h : i.val < 136428
            case pos =>
              have hir : i = (136427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136427
            case neg =>
              by_cases h : i.val < 136429
              case pos =>
                have hir : i = (136428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136428
              case neg =>
                have hir : i = (136429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136429
          case neg =>
            by_cases h : i.val < 136431
            case pos =>
              have hir : i = (136430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136430
            case neg =>
              by_cases h : i.val < 136432
              case pos =>
                have hir : i = (136431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136431
              case neg =>
                have hir : i = (136432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136432
        case neg =>
          by_cases h : i.val < 136436
          case pos =>
            by_cases h : i.val < 136434
            case pos =>
              have hir : i = (136433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136433
            case neg =>
              by_cases h : i.val < 136435
              case pos =>
                have hir : i = (136434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136434
              case neg =>
                have hir : i = (136435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136435
          case neg =>
            by_cases h : i.val < 136438
            case pos =>
              by_cases h : i.val < 136437
              case pos =>
                have hir : i = (136436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136436
              case neg =>
                have hir : i = (136437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136437
            case neg =>
              by_cases h : i.val < 136439
              case pos =>
                have hir : i = (136438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136438
              case neg =>
                have hir : i = (136439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I027

/-- The complete scalar relation interval [136440,136540). -/
theorem I028 (i : Fin 149155) (hlo : 136440 ≤ i.val) (hhi : i.val < 136540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 136490
  case pos =>
    by_cases h : i.val < 136465
    case pos =>
      by_cases h : i.val < 136452
      case pos =>
        by_cases h : i.val < 136446
        case pos =>
          by_cases h : i.val < 136443
          case pos =>
            by_cases h : i.val < 136441
            case pos =>
              have hir : i = (136440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136440
            case neg =>
              by_cases h : i.val < 136442
              case pos =>
                have hir : i = (136441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136441
              case neg =>
                have hir : i = (136442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136442
          case neg =>
            by_cases h : i.val < 136444
            case pos =>
              have hir : i = (136443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136443
            case neg =>
              by_cases h : i.val < 136445
              case pos =>
                have hir : i = (136444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136444
              case neg =>
                have hir : i = (136445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136445
        case neg =>
          by_cases h : i.val < 136449
          case pos =>
            by_cases h : i.val < 136447
            case pos =>
              have hir : i = (136446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136446
            case neg =>
              by_cases h : i.val < 136448
              case pos =>
                have hir : i = (136447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136447
              case neg =>
                have hir : i = (136448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136448
          case neg =>
            by_cases h : i.val < 136450
            case pos =>
              have hir : i = (136449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136449
            case neg =>
              by_cases h : i.val < 136451
              case pos =>
                have hir : i = (136450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136450
              case neg =>
                have hir : i = (136451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136451
      case neg =>
        by_cases h : i.val < 136458
        case pos =>
          by_cases h : i.val < 136455
          case pos =>
            by_cases h : i.val < 136453
            case pos =>
              have hir : i = (136452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136452
            case neg =>
              by_cases h : i.val < 136454
              case pos =>
                have hir : i = (136453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136453
              case neg =>
                have hir : i = (136454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136454
          case neg =>
            by_cases h : i.val < 136456
            case pos =>
              have hir : i = (136455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136455
            case neg =>
              by_cases h : i.val < 136457
              case pos =>
                have hir : i = (136456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136456
              case neg =>
                have hir : i = (136457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136457
        case neg =>
          by_cases h : i.val < 136461
          case pos =>
            by_cases h : i.val < 136459
            case pos =>
              have hir : i = (136458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136458
            case neg =>
              by_cases h : i.val < 136460
              case pos =>
                have hir : i = (136459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136459
              case neg =>
                have hir : i = (136460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136460
          case neg =>
            by_cases h : i.val < 136463
            case pos =>
              by_cases h : i.val < 136462
              case pos =>
                have hir : i = (136461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136461
              case neg =>
                have hir : i = (136462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136462
            case neg =>
              by_cases h : i.val < 136464
              case pos =>
                have hir : i = (136463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136463
              case neg =>
                have hir : i = (136464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136464
    case neg =>
      by_cases h : i.val < 136477
      case pos =>
        by_cases h : i.val < 136471
        case pos =>
          by_cases h : i.val < 136468
          case pos =>
            by_cases h : i.val < 136466
            case pos =>
              have hir : i = (136465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136465
            case neg =>
              by_cases h : i.val < 136467
              case pos =>
                have hir : i = (136466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136466
              case neg =>
                have hir : i = (136467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136467
          case neg =>
            by_cases h : i.val < 136469
            case pos =>
              have hir : i = (136468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136468
            case neg =>
              by_cases h : i.val < 136470
              case pos =>
                have hir : i = (136469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136469
              case neg =>
                have hir : i = (136470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136470
        case neg =>
          by_cases h : i.val < 136474
          case pos =>
            by_cases h : i.val < 136472
            case pos =>
              have hir : i = (136471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136471
            case neg =>
              by_cases h : i.val < 136473
              case pos =>
                have hir : i = (136472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136472
              case neg =>
                have hir : i = (136473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136473
          case neg =>
            by_cases h : i.val < 136475
            case pos =>
              have hir : i = (136474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136474
            case neg =>
              by_cases h : i.val < 136476
              case pos =>
                have hir : i = (136475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136475
              case neg =>
                have hir : i = (136476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136476
      case neg =>
        by_cases h : i.val < 136483
        case pos =>
          by_cases h : i.val < 136480
          case pos =>
            by_cases h : i.val < 136478
            case pos =>
              have hir : i = (136477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136477
            case neg =>
              by_cases h : i.val < 136479
              case pos =>
                have hir : i = (136478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136478
              case neg =>
                have hir : i = (136479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136479
          case neg =>
            by_cases h : i.val < 136481
            case pos =>
              have hir : i = (136480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136480
            case neg =>
              by_cases h : i.val < 136482
              case pos =>
                have hir : i = (136481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136481
              case neg =>
                have hir : i = (136482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136482
        case neg =>
          by_cases h : i.val < 136486
          case pos =>
            by_cases h : i.val < 136484
            case pos =>
              have hir : i = (136483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136483
            case neg =>
              by_cases h : i.val < 136485
              case pos =>
                have hir : i = (136484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136484
              case neg =>
                have hir : i = (136485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136485
          case neg =>
            by_cases h : i.val < 136488
            case pos =>
              by_cases h : i.val < 136487
              case pos =>
                have hir : i = (136486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136486
              case neg =>
                have hir : i = (136487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136487
            case neg =>
              by_cases h : i.val < 136489
              case pos =>
                have hir : i = (136488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136488
              case neg =>
                have hir : i = (136489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136489
  case neg =>
    by_cases h : i.val < 136515
    case pos =>
      by_cases h : i.val < 136502
      case pos =>
        by_cases h : i.val < 136496
        case pos =>
          by_cases h : i.val < 136493
          case pos =>
            by_cases h : i.val < 136491
            case pos =>
              have hir : i = (136490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136490
            case neg =>
              by_cases h : i.val < 136492
              case pos =>
                have hir : i = (136491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136491
              case neg =>
                have hir : i = (136492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136492
          case neg =>
            by_cases h : i.val < 136494
            case pos =>
              have hir : i = (136493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136493
            case neg =>
              by_cases h : i.val < 136495
              case pos =>
                have hir : i = (136494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136494
              case neg =>
                have hir : i = (136495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136495
        case neg =>
          by_cases h : i.val < 136499
          case pos =>
            by_cases h : i.val < 136497
            case pos =>
              have hir : i = (136496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136496
            case neg =>
              by_cases h : i.val < 136498
              case pos =>
                have hir : i = (136497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136497
              case neg =>
                have hir : i = (136498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136498
          case neg =>
            by_cases h : i.val < 136500
            case pos =>
              have hir : i = (136499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136499
            case neg =>
              by_cases h : i.val < 136501
              case pos =>
                have hir : i = (136500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136500
              case neg =>
                have hir : i = (136501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136501
      case neg =>
        by_cases h : i.val < 136508
        case pos =>
          by_cases h : i.val < 136505
          case pos =>
            by_cases h : i.val < 136503
            case pos =>
              have hir : i = (136502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136502
            case neg =>
              by_cases h : i.val < 136504
              case pos =>
                have hir : i = (136503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136503
              case neg =>
                have hir : i = (136504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136504
          case neg =>
            by_cases h : i.val < 136506
            case pos =>
              have hir : i = (136505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136505
            case neg =>
              by_cases h : i.val < 136507
              case pos =>
                have hir : i = (136506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136506
              case neg =>
                have hir : i = (136507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136507
        case neg =>
          by_cases h : i.val < 136511
          case pos =>
            by_cases h : i.val < 136509
            case pos =>
              have hir : i = (136508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136508
            case neg =>
              by_cases h : i.val < 136510
              case pos =>
                have hir : i = (136509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136509
              case neg =>
                have hir : i = (136510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136510
          case neg =>
            by_cases h : i.val < 136513
            case pos =>
              by_cases h : i.val < 136512
              case pos =>
                have hir : i = (136511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136511
              case neg =>
                have hir : i = (136512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136512
            case neg =>
              by_cases h : i.val < 136514
              case pos =>
                have hir : i = (136513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136513
              case neg =>
                have hir : i = (136514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136514
    case neg =>
      by_cases h : i.val < 136527
      case pos =>
        by_cases h : i.val < 136521
        case pos =>
          by_cases h : i.val < 136518
          case pos =>
            by_cases h : i.val < 136516
            case pos =>
              have hir : i = (136515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136515
            case neg =>
              by_cases h : i.val < 136517
              case pos =>
                have hir : i = (136516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136516
              case neg =>
                have hir : i = (136517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136517
          case neg =>
            by_cases h : i.val < 136519
            case pos =>
              have hir : i = (136518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136518
            case neg =>
              by_cases h : i.val < 136520
              case pos =>
                have hir : i = (136519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136519
              case neg =>
                have hir : i = (136520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136520
        case neg =>
          by_cases h : i.val < 136524
          case pos =>
            by_cases h : i.val < 136522
            case pos =>
              have hir : i = (136521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136521
            case neg =>
              by_cases h : i.val < 136523
              case pos =>
                have hir : i = (136522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136522
              case neg =>
                have hir : i = (136523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136523
          case neg =>
            by_cases h : i.val < 136525
            case pos =>
              have hir : i = (136524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136524
            case neg =>
              by_cases h : i.val < 136526
              case pos =>
                have hir : i = (136525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136525
              case neg =>
                have hir : i = (136526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136526
      case neg =>
        by_cases h : i.val < 136533
        case pos =>
          by_cases h : i.val < 136530
          case pos =>
            by_cases h : i.val < 136528
            case pos =>
              have hir : i = (136527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136527
            case neg =>
              by_cases h : i.val < 136529
              case pos =>
                have hir : i = (136528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136528
              case neg =>
                have hir : i = (136529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136529
          case neg =>
            by_cases h : i.val < 136531
            case pos =>
              have hir : i = (136530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136530
            case neg =>
              by_cases h : i.val < 136532
              case pos =>
                have hir : i = (136531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136531
              case neg =>
                have hir : i = (136532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136532
        case neg =>
          by_cases h : i.val < 136536
          case pos =>
            by_cases h : i.val < 136534
            case pos =>
              have hir : i = (136533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136533
            case neg =>
              by_cases h : i.val < 136535
              case pos =>
                have hir : i = (136534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136534
              case neg =>
                have hir : i = (136535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136535
          case neg =>
            by_cases h : i.val < 136538
            case pos =>
              by_cases h : i.val < 136537
              case pos =>
                have hir : i = (136536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136536
              case neg =>
                have hir : i = (136537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136537
            case neg =>
              by_cases h : i.val < 136539
              case pos =>
                have hir : i = (136538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136538
              case neg =>
                have hir : i = (136539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I028

/-- The complete scalar relation interval [136540,136640). -/
theorem I029 (i : Fin 149155) (hlo : 136540 ≤ i.val) (hhi : i.val < 136640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 136590
  case pos =>
    by_cases h : i.val < 136565
    case pos =>
      by_cases h : i.val < 136552
      case pos =>
        by_cases h : i.val < 136546
        case pos =>
          by_cases h : i.val < 136543
          case pos =>
            by_cases h : i.val < 136541
            case pos =>
              have hir : i = (136540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136540
            case neg =>
              by_cases h : i.val < 136542
              case pos =>
                have hir : i = (136541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136541
              case neg =>
                have hir : i = (136542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136542
          case neg =>
            by_cases h : i.val < 136544
            case pos =>
              have hir : i = (136543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136543
            case neg =>
              by_cases h : i.val < 136545
              case pos =>
                have hir : i = (136544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136544
              case neg =>
                have hir : i = (136545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136545
        case neg =>
          by_cases h : i.val < 136549
          case pos =>
            by_cases h : i.val < 136547
            case pos =>
              have hir : i = (136546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136546
            case neg =>
              by_cases h : i.val < 136548
              case pos =>
                have hir : i = (136547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136547
              case neg =>
                have hir : i = (136548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136548
          case neg =>
            by_cases h : i.val < 136550
            case pos =>
              have hir : i = (136549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136549
            case neg =>
              by_cases h : i.val < 136551
              case pos =>
                have hir : i = (136550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136550
              case neg =>
                have hir : i = (136551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136551
      case neg =>
        by_cases h : i.val < 136558
        case pos =>
          by_cases h : i.val < 136555
          case pos =>
            by_cases h : i.val < 136553
            case pos =>
              have hir : i = (136552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136552
            case neg =>
              by_cases h : i.val < 136554
              case pos =>
                have hir : i = (136553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136553
              case neg =>
                have hir : i = (136554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136554
          case neg =>
            by_cases h : i.val < 136556
            case pos =>
              have hir : i = (136555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136555
            case neg =>
              by_cases h : i.val < 136557
              case pos =>
                have hir : i = (136556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136556
              case neg =>
                have hir : i = (136557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136557
        case neg =>
          by_cases h : i.val < 136561
          case pos =>
            by_cases h : i.val < 136559
            case pos =>
              have hir : i = (136558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136558
            case neg =>
              by_cases h : i.val < 136560
              case pos =>
                have hir : i = (136559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136559
              case neg =>
                have hir : i = (136560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136560
          case neg =>
            by_cases h : i.val < 136563
            case pos =>
              by_cases h : i.val < 136562
              case pos =>
                have hir : i = (136561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136561
              case neg =>
                have hir : i = (136562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136562
            case neg =>
              by_cases h : i.val < 136564
              case pos =>
                have hir : i = (136563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136563
              case neg =>
                have hir : i = (136564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136564
    case neg =>
      by_cases h : i.val < 136577
      case pos =>
        by_cases h : i.val < 136571
        case pos =>
          by_cases h : i.val < 136568
          case pos =>
            by_cases h : i.val < 136566
            case pos =>
              have hir : i = (136565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136565
            case neg =>
              by_cases h : i.val < 136567
              case pos =>
                have hir : i = (136566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136566
              case neg =>
                have hir : i = (136567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136567
          case neg =>
            by_cases h : i.val < 136569
            case pos =>
              have hir : i = (136568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136568
            case neg =>
              by_cases h : i.val < 136570
              case pos =>
                have hir : i = (136569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136569
              case neg =>
                have hir : i = (136570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136570
        case neg =>
          by_cases h : i.val < 136574
          case pos =>
            by_cases h : i.val < 136572
            case pos =>
              have hir : i = (136571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136571
            case neg =>
              by_cases h : i.val < 136573
              case pos =>
                have hir : i = (136572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136572
              case neg =>
                have hir : i = (136573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136573
          case neg =>
            by_cases h : i.val < 136575
            case pos =>
              have hir : i = (136574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136574
            case neg =>
              by_cases h : i.val < 136576
              case pos =>
                have hir : i = (136575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136575
              case neg =>
                have hir : i = (136576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136576
      case neg =>
        by_cases h : i.val < 136583
        case pos =>
          by_cases h : i.val < 136580
          case pos =>
            by_cases h : i.val < 136578
            case pos =>
              have hir : i = (136577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136577
            case neg =>
              by_cases h : i.val < 136579
              case pos =>
                have hir : i = (136578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136578
              case neg =>
                have hir : i = (136579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136579
          case neg =>
            by_cases h : i.val < 136581
            case pos =>
              have hir : i = (136580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136580
            case neg =>
              by_cases h : i.val < 136582
              case pos =>
                have hir : i = (136581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136581
              case neg =>
                have hir : i = (136582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136582
        case neg =>
          by_cases h : i.val < 136586
          case pos =>
            by_cases h : i.val < 136584
            case pos =>
              have hir : i = (136583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136583
            case neg =>
              by_cases h : i.val < 136585
              case pos =>
                have hir : i = (136584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136584
              case neg =>
                have hir : i = (136585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136585
          case neg =>
            by_cases h : i.val < 136588
            case pos =>
              by_cases h : i.val < 136587
              case pos =>
                have hir : i = (136586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136586
              case neg =>
                have hir : i = (136587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136587
            case neg =>
              by_cases h : i.val < 136589
              case pos =>
                have hir : i = (136588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136588
              case neg =>
                have hir : i = (136589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136589
  case neg =>
    by_cases h : i.val < 136615
    case pos =>
      by_cases h : i.val < 136602
      case pos =>
        by_cases h : i.val < 136596
        case pos =>
          by_cases h : i.val < 136593
          case pos =>
            by_cases h : i.val < 136591
            case pos =>
              have hir : i = (136590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136590
            case neg =>
              by_cases h : i.val < 136592
              case pos =>
                have hir : i = (136591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136591
              case neg =>
                have hir : i = (136592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136592
          case neg =>
            by_cases h : i.val < 136594
            case pos =>
              have hir : i = (136593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136593
            case neg =>
              by_cases h : i.val < 136595
              case pos =>
                have hir : i = (136594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136594
              case neg =>
                have hir : i = (136595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136595
        case neg =>
          by_cases h : i.val < 136599
          case pos =>
            by_cases h : i.val < 136597
            case pos =>
              have hir : i = (136596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136596
            case neg =>
              by_cases h : i.val < 136598
              case pos =>
                have hir : i = (136597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136597
              case neg =>
                have hir : i = (136598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136598
          case neg =>
            by_cases h : i.val < 136600
            case pos =>
              have hir : i = (136599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136599
            case neg =>
              by_cases h : i.val < 136601
              case pos =>
                have hir : i = (136600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136600
              case neg =>
                have hir : i = (136601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136601
      case neg =>
        by_cases h : i.val < 136608
        case pos =>
          by_cases h : i.val < 136605
          case pos =>
            by_cases h : i.val < 136603
            case pos =>
              have hir : i = (136602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136602
            case neg =>
              by_cases h : i.val < 136604
              case pos =>
                have hir : i = (136603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136603
              case neg =>
                have hir : i = (136604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136604
          case neg =>
            by_cases h : i.val < 136606
            case pos =>
              have hir : i = (136605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136605
            case neg =>
              by_cases h : i.val < 136607
              case pos =>
                have hir : i = (136606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136606
              case neg =>
                have hir : i = (136607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136607
        case neg =>
          by_cases h : i.val < 136611
          case pos =>
            by_cases h : i.val < 136609
            case pos =>
              have hir : i = (136608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136608
            case neg =>
              by_cases h : i.val < 136610
              case pos =>
                have hir : i = (136609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136609
              case neg =>
                have hir : i = (136610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136610
          case neg =>
            by_cases h : i.val < 136613
            case pos =>
              by_cases h : i.val < 136612
              case pos =>
                have hir : i = (136611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136611
              case neg =>
                have hir : i = (136612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136612
            case neg =>
              by_cases h : i.val < 136614
              case pos =>
                have hir : i = (136613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136613
              case neg =>
                have hir : i = (136614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136614
    case neg =>
      by_cases h : i.val < 136627
      case pos =>
        by_cases h : i.val < 136621
        case pos =>
          by_cases h : i.val < 136618
          case pos =>
            by_cases h : i.val < 136616
            case pos =>
              have hir : i = (136615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136615
            case neg =>
              by_cases h : i.val < 136617
              case pos =>
                have hir : i = (136616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136616
              case neg =>
                have hir : i = (136617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136617
          case neg =>
            by_cases h : i.val < 136619
            case pos =>
              have hir : i = (136618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136618
            case neg =>
              by_cases h : i.val < 136620
              case pos =>
                have hir : i = (136619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136619
              case neg =>
                have hir : i = (136620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136620
        case neg =>
          by_cases h : i.val < 136624
          case pos =>
            by_cases h : i.val < 136622
            case pos =>
              have hir : i = (136621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136621
            case neg =>
              by_cases h : i.val < 136623
              case pos =>
                have hir : i = (136622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136622
              case neg =>
                have hir : i = (136623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136623
          case neg =>
            by_cases h : i.val < 136625
            case pos =>
              have hir : i = (136624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136624
            case neg =>
              by_cases h : i.val < 136626
              case pos =>
                have hir : i = (136625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136625
              case neg =>
                have hir : i = (136626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136626
      case neg =>
        by_cases h : i.val < 136633
        case pos =>
          by_cases h : i.val < 136630
          case pos =>
            by_cases h : i.val < 136628
            case pos =>
              have hir : i = (136627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136627
            case neg =>
              by_cases h : i.val < 136629
              case pos =>
                have hir : i = (136628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136628
              case neg =>
                have hir : i = (136629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136629
          case neg =>
            by_cases h : i.val < 136631
            case pos =>
              have hir : i = (136630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136630
            case neg =>
              by_cases h : i.val < 136632
              case pos =>
                have hir : i = (136631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136631
              case neg =>
                have hir : i = (136632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136632
        case neg =>
          by_cases h : i.val < 136636
          case pos =>
            by_cases h : i.val < 136634
            case pos =>
              have hir : i = (136633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_136633
            case neg =>
              by_cases h : i.val < 136635
              case pos =>
                have hir : i = (136634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136634
              case neg =>
                have hir : i = (136635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136635
          case neg =>
            by_cases h : i.val < 136638
            case pos =>
              by_cases h : i.val < 136637
              case pos =>
                have hir : i = (136636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136636
              case neg =>
                have hir : i = (136637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136637
            case neg =>
              by_cases h : i.val < 136639
              case pos =>
                have hir : i = (136638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136638
              case neg =>
                have hir : i = (136639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_136639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I029

end Elkies28.K28ScalarFactorization.Intervals
