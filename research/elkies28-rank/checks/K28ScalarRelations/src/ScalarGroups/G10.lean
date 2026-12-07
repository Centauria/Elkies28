import ScalarRows.H099
import ScalarRows.H100
import ScalarRows.H101
import ScalarRows.H102
import ScalarRows.H103
import ScalarRows.H104
import ScalarRows.H105
import ScalarRows.H106
import ScalarRows.H107
import ScalarRows.H108
import ScalarRows.H109

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [143640,143740). -/
theorem I100 (i : Fin 149155) (hlo : 143640 ≤ i.val) (hhi : i.val < 143740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 143690
  case pos =>
    by_cases h : i.val < 143665
    case pos =>
      by_cases h : i.val < 143652
      case pos =>
        by_cases h : i.val < 143646
        case pos =>
          by_cases h : i.val < 143643
          case pos =>
            by_cases h : i.val < 143641
            case pos =>
              have hir : i = (143640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143640
            case neg =>
              by_cases h : i.val < 143642
              case pos =>
                have hir : i = (143641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143641
              case neg =>
                have hir : i = (143642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143642
          case neg =>
            by_cases h : i.val < 143644
            case pos =>
              have hir : i = (143643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143643
            case neg =>
              by_cases h : i.val < 143645
              case pos =>
                have hir : i = (143644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143644
              case neg =>
                have hir : i = (143645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143645
        case neg =>
          by_cases h : i.val < 143649
          case pos =>
            by_cases h : i.val < 143647
            case pos =>
              have hir : i = (143646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143646
            case neg =>
              by_cases h : i.val < 143648
              case pos =>
                have hir : i = (143647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143647
              case neg =>
                have hir : i = (143648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143648
          case neg =>
            by_cases h : i.val < 143650
            case pos =>
              have hir : i = (143649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143649
            case neg =>
              by_cases h : i.val < 143651
              case pos =>
                have hir : i = (143650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143650
              case neg =>
                have hir : i = (143651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143651
      case neg =>
        by_cases h : i.val < 143658
        case pos =>
          by_cases h : i.val < 143655
          case pos =>
            by_cases h : i.val < 143653
            case pos =>
              have hir : i = (143652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143652
            case neg =>
              by_cases h : i.val < 143654
              case pos =>
                have hir : i = (143653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143653
              case neg =>
                have hir : i = (143654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143654
          case neg =>
            by_cases h : i.val < 143656
            case pos =>
              have hir : i = (143655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143655
            case neg =>
              by_cases h : i.val < 143657
              case pos =>
                have hir : i = (143656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143656
              case neg =>
                have hir : i = (143657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143657
        case neg =>
          by_cases h : i.val < 143661
          case pos =>
            by_cases h : i.val < 143659
            case pos =>
              have hir : i = (143658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143658
            case neg =>
              by_cases h : i.val < 143660
              case pos =>
                have hir : i = (143659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143659
              case neg =>
                have hir : i = (143660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143660
          case neg =>
            by_cases h : i.val < 143663
            case pos =>
              by_cases h : i.val < 143662
              case pos =>
                have hir : i = (143661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143661
              case neg =>
                have hir : i = (143662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143662
            case neg =>
              by_cases h : i.val < 143664
              case pos =>
                have hir : i = (143663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143663
              case neg =>
                have hir : i = (143664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143664
    case neg =>
      by_cases h : i.val < 143677
      case pos =>
        by_cases h : i.val < 143671
        case pos =>
          by_cases h : i.val < 143668
          case pos =>
            by_cases h : i.val < 143666
            case pos =>
              have hir : i = (143665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143665
            case neg =>
              by_cases h : i.val < 143667
              case pos =>
                have hir : i = (143666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143666
              case neg =>
                have hir : i = (143667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143667
          case neg =>
            by_cases h : i.val < 143669
            case pos =>
              have hir : i = (143668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143668
            case neg =>
              by_cases h : i.val < 143670
              case pos =>
                have hir : i = (143669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143669
              case neg =>
                have hir : i = (143670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143670
        case neg =>
          by_cases h : i.val < 143674
          case pos =>
            by_cases h : i.val < 143672
            case pos =>
              have hir : i = (143671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143671
            case neg =>
              by_cases h : i.val < 143673
              case pos =>
                have hir : i = (143672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143672
              case neg =>
                have hir : i = (143673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143673
          case neg =>
            by_cases h : i.val < 143675
            case pos =>
              have hir : i = (143674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143674
            case neg =>
              by_cases h : i.val < 143676
              case pos =>
                have hir : i = (143675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143675
              case neg =>
                have hir : i = (143676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143676
      case neg =>
        by_cases h : i.val < 143683
        case pos =>
          by_cases h : i.val < 143680
          case pos =>
            by_cases h : i.val < 143678
            case pos =>
              have hir : i = (143677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143677
            case neg =>
              by_cases h : i.val < 143679
              case pos =>
                have hir : i = (143678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143678
              case neg =>
                have hir : i = (143679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143679
          case neg =>
            by_cases h : i.val < 143681
            case pos =>
              have hir : i = (143680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143680
            case neg =>
              by_cases h : i.val < 143682
              case pos =>
                have hir : i = (143681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143681
              case neg =>
                have hir : i = (143682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143682
        case neg =>
          by_cases h : i.val < 143686
          case pos =>
            by_cases h : i.val < 143684
            case pos =>
              have hir : i = (143683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143683
            case neg =>
              by_cases h : i.val < 143685
              case pos =>
                have hir : i = (143684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143684
              case neg =>
                have hir : i = (143685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143685
          case neg =>
            by_cases h : i.val < 143688
            case pos =>
              by_cases h : i.val < 143687
              case pos =>
                have hir : i = (143686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143686
              case neg =>
                have hir : i = (143687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143687
            case neg =>
              by_cases h : i.val < 143689
              case pos =>
                have hir : i = (143688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143688
              case neg =>
                have hir : i = (143689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143689
  case neg =>
    by_cases h : i.val < 143715
    case pos =>
      by_cases h : i.val < 143702
      case pos =>
        by_cases h : i.val < 143696
        case pos =>
          by_cases h : i.val < 143693
          case pos =>
            by_cases h : i.val < 143691
            case pos =>
              have hir : i = (143690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143690
            case neg =>
              by_cases h : i.val < 143692
              case pos =>
                have hir : i = (143691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143691
              case neg =>
                have hir : i = (143692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143692
          case neg =>
            by_cases h : i.val < 143694
            case pos =>
              have hir : i = (143693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143693
            case neg =>
              by_cases h : i.val < 143695
              case pos =>
                have hir : i = (143694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143694
              case neg =>
                have hir : i = (143695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143695
        case neg =>
          by_cases h : i.val < 143699
          case pos =>
            by_cases h : i.val < 143697
            case pos =>
              have hir : i = (143696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143696
            case neg =>
              by_cases h : i.val < 143698
              case pos =>
                have hir : i = (143697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143697
              case neg =>
                have hir : i = (143698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143698
          case neg =>
            by_cases h : i.val < 143700
            case pos =>
              have hir : i = (143699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143699
            case neg =>
              by_cases h : i.val < 143701
              case pos =>
                have hir : i = (143700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143700
              case neg =>
                have hir : i = (143701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143701
      case neg =>
        by_cases h : i.val < 143708
        case pos =>
          by_cases h : i.val < 143705
          case pos =>
            by_cases h : i.val < 143703
            case pos =>
              have hir : i = (143702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143702
            case neg =>
              by_cases h : i.val < 143704
              case pos =>
                have hir : i = (143703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143703
              case neg =>
                have hir : i = (143704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143704
          case neg =>
            by_cases h : i.val < 143706
            case pos =>
              have hir : i = (143705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143705
            case neg =>
              by_cases h : i.val < 143707
              case pos =>
                have hir : i = (143706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143706
              case neg =>
                have hir : i = (143707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143707
        case neg =>
          by_cases h : i.val < 143711
          case pos =>
            by_cases h : i.val < 143709
            case pos =>
              have hir : i = (143708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143708
            case neg =>
              by_cases h : i.val < 143710
              case pos =>
                have hir : i = (143709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143709
              case neg =>
                have hir : i = (143710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143710
          case neg =>
            by_cases h : i.val < 143713
            case pos =>
              by_cases h : i.val < 143712
              case pos =>
                have hir : i = (143711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143711
              case neg =>
                have hir : i = (143712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143712
            case neg =>
              by_cases h : i.val < 143714
              case pos =>
                have hir : i = (143713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143713
              case neg =>
                have hir : i = (143714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143714
    case neg =>
      by_cases h : i.val < 143727
      case pos =>
        by_cases h : i.val < 143721
        case pos =>
          by_cases h : i.val < 143718
          case pos =>
            by_cases h : i.val < 143716
            case pos =>
              have hir : i = (143715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143715
            case neg =>
              by_cases h : i.val < 143717
              case pos =>
                have hir : i = (143716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143716
              case neg =>
                have hir : i = (143717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143717
          case neg =>
            by_cases h : i.val < 143719
            case pos =>
              have hir : i = (143718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143718
            case neg =>
              by_cases h : i.val < 143720
              case pos =>
                have hir : i = (143719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143719
              case neg =>
                have hir : i = (143720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143720
        case neg =>
          by_cases h : i.val < 143724
          case pos =>
            by_cases h : i.val < 143722
            case pos =>
              have hir : i = (143721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143721
            case neg =>
              by_cases h : i.val < 143723
              case pos =>
                have hir : i = (143722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143722
              case neg =>
                have hir : i = (143723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143723
          case neg =>
            by_cases h : i.val < 143725
            case pos =>
              have hir : i = (143724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143724
            case neg =>
              by_cases h : i.val < 143726
              case pos =>
                have hir : i = (143725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143725
              case neg =>
                have hir : i = (143726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143726
      case neg =>
        by_cases h : i.val < 143733
        case pos =>
          by_cases h : i.val < 143730
          case pos =>
            by_cases h : i.val < 143728
            case pos =>
              have hir : i = (143727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143727
            case neg =>
              by_cases h : i.val < 143729
              case pos =>
                have hir : i = (143728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143728
              case neg =>
                have hir : i = (143729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143729
          case neg =>
            by_cases h : i.val < 143731
            case pos =>
              have hir : i = (143730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143730
            case neg =>
              by_cases h : i.val < 143732
              case pos =>
                have hir : i = (143731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143731
              case neg =>
                have hir : i = (143732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143732
        case neg =>
          by_cases h : i.val < 143736
          case pos =>
            by_cases h : i.val < 143734
            case pos =>
              have hir : i = (143733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143733
            case neg =>
              by_cases h : i.val < 143735
              case pos =>
                have hir : i = (143734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143734
              case neg =>
                have hir : i = (143735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143735
          case neg =>
            by_cases h : i.val < 143738
            case pos =>
              by_cases h : i.val < 143737
              case pos =>
                have hir : i = (143736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143736
              case neg =>
                have hir : i = (143737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143737
            case neg =>
              by_cases h : i.val < 143739
              case pos =>
                have hir : i = (143738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143738
              case neg =>
                have hir : i = (143739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I100

/-- The complete scalar relation interval [143740,143840). -/
theorem I101 (i : Fin 149155) (hlo : 143740 ≤ i.val) (hhi : i.val < 143840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 143790
  case pos =>
    by_cases h : i.val < 143765
    case pos =>
      by_cases h : i.val < 143752
      case pos =>
        by_cases h : i.val < 143746
        case pos =>
          by_cases h : i.val < 143743
          case pos =>
            by_cases h : i.val < 143741
            case pos =>
              have hir : i = (143740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143740
            case neg =>
              by_cases h : i.val < 143742
              case pos =>
                have hir : i = (143741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143741
              case neg =>
                have hir : i = (143742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143742
          case neg =>
            by_cases h : i.val < 143744
            case pos =>
              have hir : i = (143743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143743
            case neg =>
              by_cases h : i.val < 143745
              case pos =>
                have hir : i = (143744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143744
              case neg =>
                have hir : i = (143745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143745
        case neg =>
          by_cases h : i.val < 143749
          case pos =>
            by_cases h : i.val < 143747
            case pos =>
              have hir : i = (143746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143746
            case neg =>
              by_cases h : i.val < 143748
              case pos =>
                have hir : i = (143747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143747
              case neg =>
                have hir : i = (143748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143748
          case neg =>
            by_cases h : i.val < 143750
            case pos =>
              have hir : i = (143749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143749
            case neg =>
              by_cases h : i.val < 143751
              case pos =>
                have hir : i = (143750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143750
              case neg =>
                have hir : i = (143751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143751
      case neg =>
        by_cases h : i.val < 143758
        case pos =>
          by_cases h : i.val < 143755
          case pos =>
            by_cases h : i.val < 143753
            case pos =>
              have hir : i = (143752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143752
            case neg =>
              by_cases h : i.val < 143754
              case pos =>
                have hir : i = (143753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143753
              case neg =>
                have hir : i = (143754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143754
          case neg =>
            by_cases h : i.val < 143756
            case pos =>
              have hir : i = (143755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143755
            case neg =>
              by_cases h : i.val < 143757
              case pos =>
                have hir : i = (143756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143756
              case neg =>
                have hir : i = (143757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143757
        case neg =>
          by_cases h : i.val < 143761
          case pos =>
            by_cases h : i.val < 143759
            case pos =>
              have hir : i = (143758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143758
            case neg =>
              by_cases h : i.val < 143760
              case pos =>
                have hir : i = (143759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143759
              case neg =>
                have hir : i = (143760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143760
          case neg =>
            by_cases h : i.val < 143763
            case pos =>
              by_cases h : i.val < 143762
              case pos =>
                have hir : i = (143761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143761
              case neg =>
                have hir : i = (143762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143762
            case neg =>
              by_cases h : i.val < 143764
              case pos =>
                have hir : i = (143763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143763
              case neg =>
                have hir : i = (143764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143764
    case neg =>
      by_cases h : i.val < 143777
      case pos =>
        by_cases h : i.val < 143771
        case pos =>
          by_cases h : i.val < 143768
          case pos =>
            by_cases h : i.val < 143766
            case pos =>
              have hir : i = (143765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143765
            case neg =>
              by_cases h : i.val < 143767
              case pos =>
                have hir : i = (143766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143766
              case neg =>
                have hir : i = (143767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143767
          case neg =>
            by_cases h : i.val < 143769
            case pos =>
              have hir : i = (143768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143768
            case neg =>
              by_cases h : i.val < 143770
              case pos =>
                have hir : i = (143769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143769
              case neg =>
                have hir : i = (143770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143770
        case neg =>
          by_cases h : i.val < 143774
          case pos =>
            by_cases h : i.val < 143772
            case pos =>
              have hir : i = (143771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143771
            case neg =>
              by_cases h : i.val < 143773
              case pos =>
                have hir : i = (143772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143772
              case neg =>
                have hir : i = (143773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143773
          case neg =>
            by_cases h : i.val < 143775
            case pos =>
              have hir : i = (143774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143774
            case neg =>
              by_cases h : i.val < 143776
              case pos =>
                have hir : i = (143775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143775
              case neg =>
                have hir : i = (143776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143776
      case neg =>
        by_cases h : i.val < 143783
        case pos =>
          by_cases h : i.val < 143780
          case pos =>
            by_cases h : i.val < 143778
            case pos =>
              have hir : i = (143777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143777
            case neg =>
              by_cases h : i.val < 143779
              case pos =>
                have hir : i = (143778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143778
              case neg =>
                have hir : i = (143779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143779
          case neg =>
            by_cases h : i.val < 143781
            case pos =>
              have hir : i = (143780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143780
            case neg =>
              by_cases h : i.val < 143782
              case pos =>
                have hir : i = (143781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143781
              case neg =>
                have hir : i = (143782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143782
        case neg =>
          by_cases h : i.val < 143786
          case pos =>
            by_cases h : i.val < 143784
            case pos =>
              have hir : i = (143783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143783
            case neg =>
              by_cases h : i.val < 143785
              case pos =>
                have hir : i = (143784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143784
              case neg =>
                have hir : i = (143785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143785
          case neg =>
            by_cases h : i.val < 143788
            case pos =>
              by_cases h : i.val < 143787
              case pos =>
                have hir : i = (143786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143786
              case neg =>
                have hir : i = (143787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143787
            case neg =>
              by_cases h : i.val < 143789
              case pos =>
                have hir : i = (143788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143788
              case neg =>
                have hir : i = (143789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143789
  case neg =>
    by_cases h : i.val < 143815
    case pos =>
      by_cases h : i.val < 143802
      case pos =>
        by_cases h : i.val < 143796
        case pos =>
          by_cases h : i.val < 143793
          case pos =>
            by_cases h : i.val < 143791
            case pos =>
              have hir : i = (143790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143790
            case neg =>
              by_cases h : i.val < 143792
              case pos =>
                have hir : i = (143791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143791
              case neg =>
                have hir : i = (143792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143792
          case neg =>
            by_cases h : i.val < 143794
            case pos =>
              have hir : i = (143793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143793
            case neg =>
              by_cases h : i.val < 143795
              case pos =>
                have hir : i = (143794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143794
              case neg =>
                have hir : i = (143795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143795
        case neg =>
          by_cases h : i.val < 143799
          case pos =>
            by_cases h : i.val < 143797
            case pos =>
              have hir : i = (143796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143796
            case neg =>
              by_cases h : i.val < 143798
              case pos =>
                have hir : i = (143797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143797
              case neg =>
                have hir : i = (143798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143798
          case neg =>
            by_cases h : i.val < 143800
            case pos =>
              have hir : i = (143799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143799
            case neg =>
              by_cases h : i.val < 143801
              case pos =>
                have hir : i = (143800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143800
              case neg =>
                have hir : i = (143801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143801
      case neg =>
        by_cases h : i.val < 143808
        case pos =>
          by_cases h : i.val < 143805
          case pos =>
            by_cases h : i.val < 143803
            case pos =>
              have hir : i = (143802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143802
            case neg =>
              by_cases h : i.val < 143804
              case pos =>
                have hir : i = (143803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143803
              case neg =>
                have hir : i = (143804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143804
          case neg =>
            by_cases h : i.val < 143806
            case pos =>
              have hir : i = (143805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143805
            case neg =>
              by_cases h : i.val < 143807
              case pos =>
                have hir : i = (143806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143806
              case neg =>
                have hir : i = (143807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143807
        case neg =>
          by_cases h : i.val < 143811
          case pos =>
            by_cases h : i.val < 143809
            case pos =>
              have hir : i = (143808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143808
            case neg =>
              by_cases h : i.val < 143810
              case pos =>
                have hir : i = (143809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143809
              case neg =>
                have hir : i = (143810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143810
          case neg =>
            by_cases h : i.val < 143813
            case pos =>
              by_cases h : i.val < 143812
              case pos =>
                have hir : i = (143811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143811
              case neg =>
                have hir : i = (143812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143812
            case neg =>
              by_cases h : i.val < 143814
              case pos =>
                have hir : i = (143813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143813
              case neg =>
                have hir : i = (143814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143814
    case neg =>
      by_cases h : i.val < 143827
      case pos =>
        by_cases h : i.val < 143821
        case pos =>
          by_cases h : i.val < 143818
          case pos =>
            by_cases h : i.val < 143816
            case pos =>
              have hir : i = (143815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143815
            case neg =>
              by_cases h : i.val < 143817
              case pos =>
                have hir : i = (143816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143816
              case neg =>
                have hir : i = (143817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143817
          case neg =>
            by_cases h : i.val < 143819
            case pos =>
              have hir : i = (143818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143818
            case neg =>
              by_cases h : i.val < 143820
              case pos =>
                have hir : i = (143819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143819
              case neg =>
                have hir : i = (143820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143820
        case neg =>
          by_cases h : i.val < 143824
          case pos =>
            by_cases h : i.val < 143822
            case pos =>
              have hir : i = (143821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143821
            case neg =>
              by_cases h : i.val < 143823
              case pos =>
                have hir : i = (143822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143822
              case neg =>
                have hir : i = (143823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143823
          case neg =>
            by_cases h : i.val < 143825
            case pos =>
              have hir : i = (143824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143824
            case neg =>
              by_cases h : i.val < 143826
              case pos =>
                have hir : i = (143825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143825
              case neg =>
                have hir : i = (143826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143826
      case neg =>
        by_cases h : i.val < 143833
        case pos =>
          by_cases h : i.val < 143830
          case pos =>
            by_cases h : i.val < 143828
            case pos =>
              have hir : i = (143827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143827
            case neg =>
              by_cases h : i.val < 143829
              case pos =>
                have hir : i = (143828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143828
              case neg =>
                have hir : i = (143829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143829
          case neg =>
            by_cases h : i.val < 143831
            case pos =>
              have hir : i = (143830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143830
            case neg =>
              by_cases h : i.val < 143832
              case pos =>
                have hir : i = (143831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143831
              case neg =>
                have hir : i = (143832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143832
        case neg =>
          by_cases h : i.val < 143836
          case pos =>
            by_cases h : i.val < 143834
            case pos =>
              have hir : i = (143833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143833
            case neg =>
              by_cases h : i.val < 143835
              case pos =>
                have hir : i = (143834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143834
              case neg =>
                have hir : i = (143835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143835
          case neg =>
            by_cases h : i.val < 143838
            case pos =>
              by_cases h : i.val < 143837
              case pos =>
                have hir : i = (143836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143836
              case neg =>
                have hir : i = (143837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143837
            case neg =>
              by_cases h : i.val < 143839
              case pos =>
                have hir : i = (143838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143838
              case neg =>
                have hir : i = (143839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I101

/-- The complete scalar relation interval [143840,143940). -/
theorem I102 (i : Fin 149155) (hlo : 143840 ≤ i.val) (hhi : i.val < 143940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 143890
  case pos =>
    by_cases h : i.val < 143865
    case pos =>
      by_cases h : i.val < 143852
      case pos =>
        by_cases h : i.val < 143846
        case pos =>
          by_cases h : i.val < 143843
          case pos =>
            by_cases h : i.val < 143841
            case pos =>
              have hir : i = (143840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143840
            case neg =>
              by_cases h : i.val < 143842
              case pos =>
                have hir : i = (143841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143841
              case neg =>
                have hir : i = (143842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143842
          case neg =>
            by_cases h : i.val < 143844
            case pos =>
              have hir : i = (143843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143843
            case neg =>
              by_cases h : i.val < 143845
              case pos =>
                have hir : i = (143844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143844
              case neg =>
                have hir : i = (143845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143845
        case neg =>
          by_cases h : i.val < 143849
          case pos =>
            by_cases h : i.val < 143847
            case pos =>
              have hir : i = (143846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143846
            case neg =>
              by_cases h : i.val < 143848
              case pos =>
                have hir : i = (143847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143847
              case neg =>
                have hir : i = (143848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143848
          case neg =>
            by_cases h : i.val < 143850
            case pos =>
              have hir : i = (143849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143849
            case neg =>
              by_cases h : i.val < 143851
              case pos =>
                have hir : i = (143850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143850
              case neg =>
                have hir : i = (143851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143851
      case neg =>
        by_cases h : i.val < 143858
        case pos =>
          by_cases h : i.val < 143855
          case pos =>
            by_cases h : i.val < 143853
            case pos =>
              have hir : i = (143852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143852
            case neg =>
              by_cases h : i.val < 143854
              case pos =>
                have hir : i = (143853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143853
              case neg =>
                have hir : i = (143854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143854
          case neg =>
            by_cases h : i.val < 143856
            case pos =>
              have hir : i = (143855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143855
            case neg =>
              by_cases h : i.val < 143857
              case pos =>
                have hir : i = (143856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143856
              case neg =>
                have hir : i = (143857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143857
        case neg =>
          by_cases h : i.val < 143861
          case pos =>
            by_cases h : i.val < 143859
            case pos =>
              have hir : i = (143858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143858
            case neg =>
              by_cases h : i.val < 143860
              case pos =>
                have hir : i = (143859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143859
              case neg =>
                have hir : i = (143860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143860
          case neg =>
            by_cases h : i.val < 143863
            case pos =>
              by_cases h : i.val < 143862
              case pos =>
                have hir : i = (143861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143861
              case neg =>
                have hir : i = (143862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143862
            case neg =>
              by_cases h : i.val < 143864
              case pos =>
                have hir : i = (143863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143863
              case neg =>
                have hir : i = (143864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143864
    case neg =>
      by_cases h : i.val < 143877
      case pos =>
        by_cases h : i.val < 143871
        case pos =>
          by_cases h : i.val < 143868
          case pos =>
            by_cases h : i.val < 143866
            case pos =>
              have hir : i = (143865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143865
            case neg =>
              by_cases h : i.val < 143867
              case pos =>
                have hir : i = (143866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143866
              case neg =>
                have hir : i = (143867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143867
          case neg =>
            by_cases h : i.val < 143869
            case pos =>
              have hir : i = (143868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143868
            case neg =>
              by_cases h : i.val < 143870
              case pos =>
                have hir : i = (143869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143869
              case neg =>
                have hir : i = (143870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143870
        case neg =>
          by_cases h : i.val < 143874
          case pos =>
            by_cases h : i.val < 143872
            case pos =>
              have hir : i = (143871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143871
            case neg =>
              by_cases h : i.val < 143873
              case pos =>
                have hir : i = (143872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143872
              case neg =>
                have hir : i = (143873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143873
          case neg =>
            by_cases h : i.val < 143875
            case pos =>
              have hir : i = (143874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143874
            case neg =>
              by_cases h : i.val < 143876
              case pos =>
                have hir : i = (143875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143875
              case neg =>
                have hir : i = (143876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143876
      case neg =>
        by_cases h : i.val < 143883
        case pos =>
          by_cases h : i.val < 143880
          case pos =>
            by_cases h : i.val < 143878
            case pos =>
              have hir : i = (143877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143877
            case neg =>
              by_cases h : i.val < 143879
              case pos =>
                have hir : i = (143878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143878
              case neg =>
                have hir : i = (143879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143879
          case neg =>
            by_cases h : i.val < 143881
            case pos =>
              have hir : i = (143880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143880
            case neg =>
              by_cases h : i.val < 143882
              case pos =>
                have hir : i = (143881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143881
              case neg =>
                have hir : i = (143882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143882
        case neg =>
          by_cases h : i.val < 143886
          case pos =>
            by_cases h : i.val < 143884
            case pos =>
              have hir : i = (143883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143883
            case neg =>
              by_cases h : i.val < 143885
              case pos =>
                have hir : i = (143884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143884
              case neg =>
                have hir : i = (143885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143885
          case neg =>
            by_cases h : i.val < 143888
            case pos =>
              by_cases h : i.val < 143887
              case pos =>
                have hir : i = (143886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143886
              case neg =>
                have hir : i = (143887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143887
            case neg =>
              by_cases h : i.val < 143889
              case pos =>
                have hir : i = (143888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143888
              case neg =>
                have hir : i = (143889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143889
  case neg =>
    by_cases h : i.val < 143915
    case pos =>
      by_cases h : i.val < 143902
      case pos =>
        by_cases h : i.val < 143896
        case pos =>
          by_cases h : i.val < 143893
          case pos =>
            by_cases h : i.val < 143891
            case pos =>
              have hir : i = (143890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143890
            case neg =>
              by_cases h : i.val < 143892
              case pos =>
                have hir : i = (143891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143891
              case neg =>
                have hir : i = (143892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143892
          case neg =>
            by_cases h : i.val < 143894
            case pos =>
              have hir : i = (143893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143893
            case neg =>
              by_cases h : i.val < 143895
              case pos =>
                have hir : i = (143894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143894
              case neg =>
                have hir : i = (143895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143895
        case neg =>
          by_cases h : i.val < 143899
          case pos =>
            by_cases h : i.val < 143897
            case pos =>
              have hir : i = (143896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143896
            case neg =>
              by_cases h : i.val < 143898
              case pos =>
                have hir : i = (143897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143897
              case neg =>
                have hir : i = (143898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143898
          case neg =>
            by_cases h : i.val < 143900
            case pos =>
              have hir : i = (143899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143899
            case neg =>
              by_cases h : i.val < 143901
              case pos =>
                have hir : i = (143900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143900
              case neg =>
                have hir : i = (143901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143901
      case neg =>
        by_cases h : i.val < 143908
        case pos =>
          by_cases h : i.val < 143905
          case pos =>
            by_cases h : i.val < 143903
            case pos =>
              have hir : i = (143902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143902
            case neg =>
              by_cases h : i.val < 143904
              case pos =>
                have hir : i = (143903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143903
              case neg =>
                have hir : i = (143904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143904
          case neg =>
            by_cases h : i.val < 143906
            case pos =>
              have hir : i = (143905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143905
            case neg =>
              by_cases h : i.val < 143907
              case pos =>
                have hir : i = (143906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143906
              case neg =>
                have hir : i = (143907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143907
        case neg =>
          by_cases h : i.val < 143911
          case pos =>
            by_cases h : i.val < 143909
            case pos =>
              have hir : i = (143908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143908
            case neg =>
              by_cases h : i.val < 143910
              case pos =>
                have hir : i = (143909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143909
              case neg =>
                have hir : i = (143910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143910
          case neg =>
            by_cases h : i.val < 143913
            case pos =>
              by_cases h : i.val < 143912
              case pos =>
                have hir : i = (143911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143911
              case neg =>
                have hir : i = (143912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143912
            case neg =>
              by_cases h : i.val < 143914
              case pos =>
                have hir : i = (143913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143913
              case neg =>
                have hir : i = (143914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143914
    case neg =>
      by_cases h : i.val < 143927
      case pos =>
        by_cases h : i.val < 143921
        case pos =>
          by_cases h : i.val < 143918
          case pos =>
            by_cases h : i.val < 143916
            case pos =>
              have hir : i = (143915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143915
            case neg =>
              by_cases h : i.val < 143917
              case pos =>
                have hir : i = (143916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143916
              case neg =>
                have hir : i = (143917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143917
          case neg =>
            by_cases h : i.val < 143919
            case pos =>
              have hir : i = (143918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143918
            case neg =>
              by_cases h : i.val < 143920
              case pos =>
                have hir : i = (143919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143919
              case neg =>
                have hir : i = (143920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143920
        case neg =>
          by_cases h : i.val < 143924
          case pos =>
            by_cases h : i.val < 143922
            case pos =>
              have hir : i = (143921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143921
            case neg =>
              by_cases h : i.val < 143923
              case pos =>
                have hir : i = (143922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143922
              case neg =>
                have hir : i = (143923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143923
          case neg =>
            by_cases h : i.val < 143925
            case pos =>
              have hir : i = (143924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143924
            case neg =>
              by_cases h : i.val < 143926
              case pos =>
                have hir : i = (143925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143925
              case neg =>
                have hir : i = (143926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143926
      case neg =>
        by_cases h : i.val < 143933
        case pos =>
          by_cases h : i.val < 143930
          case pos =>
            by_cases h : i.val < 143928
            case pos =>
              have hir : i = (143927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143927
            case neg =>
              by_cases h : i.val < 143929
              case pos =>
                have hir : i = (143928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143928
              case neg =>
                have hir : i = (143929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143929
          case neg =>
            by_cases h : i.val < 143931
            case pos =>
              have hir : i = (143930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143930
            case neg =>
              by_cases h : i.val < 143932
              case pos =>
                have hir : i = (143931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143931
              case neg =>
                have hir : i = (143932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143932
        case neg =>
          by_cases h : i.val < 143936
          case pos =>
            by_cases h : i.val < 143934
            case pos =>
              have hir : i = (143933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143933
            case neg =>
              by_cases h : i.val < 143935
              case pos =>
                have hir : i = (143934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143934
              case neg =>
                have hir : i = (143935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143935
          case neg =>
            by_cases h : i.val < 143938
            case pos =>
              by_cases h : i.val < 143937
              case pos =>
                have hir : i = (143936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143936
              case neg =>
                have hir : i = (143937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143937
            case neg =>
              by_cases h : i.val < 143939
              case pos =>
                have hir : i = (143938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143938
              case neg =>
                have hir : i = (143939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I102

/-- The complete scalar relation interval [143940,144040). -/
theorem I103 (i : Fin 149155) (hlo : 143940 ≤ i.val) (hhi : i.val < 144040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 143990
  case pos =>
    by_cases h : i.val < 143965
    case pos =>
      by_cases h : i.val < 143952
      case pos =>
        by_cases h : i.val < 143946
        case pos =>
          by_cases h : i.val < 143943
          case pos =>
            by_cases h : i.val < 143941
            case pos =>
              have hir : i = (143940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143940
            case neg =>
              by_cases h : i.val < 143942
              case pos =>
                have hir : i = (143941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143941
              case neg =>
                have hir : i = (143942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143942
          case neg =>
            by_cases h : i.val < 143944
            case pos =>
              have hir : i = (143943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143943
            case neg =>
              by_cases h : i.val < 143945
              case pos =>
                have hir : i = (143944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143944
              case neg =>
                have hir : i = (143945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143945
        case neg =>
          by_cases h : i.val < 143949
          case pos =>
            by_cases h : i.val < 143947
            case pos =>
              have hir : i = (143946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143946
            case neg =>
              by_cases h : i.val < 143948
              case pos =>
                have hir : i = (143947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143947
              case neg =>
                have hir : i = (143948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143948
          case neg =>
            by_cases h : i.val < 143950
            case pos =>
              have hir : i = (143949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143949
            case neg =>
              by_cases h : i.val < 143951
              case pos =>
                have hir : i = (143950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143950
              case neg =>
                have hir : i = (143951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143951
      case neg =>
        by_cases h : i.val < 143958
        case pos =>
          by_cases h : i.val < 143955
          case pos =>
            by_cases h : i.val < 143953
            case pos =>
              have hir : i = (143952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143952
            case neg =>
              by_cases h : i.val < 143954
              case pos =>
                have hir : i = (143953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143953
              case neg =>
                have hir : i = (143954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143954
          case neg =>
            by_cases h : i.val < 143956
            case pos =>
              have hir : i = (143955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143955
            case neg =>
              by_cases h : i.val < 143957
              case pos =>
                have hir : i = (143956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143956
              case neg =>
                have hir : i = (143957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143957
        case neg =>
          by_cases h : i.val < 143961
          case pos =>
            by_cases h : i.val < 143959
            case pos =>
              have hir : i = (143958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143958
            case neg =>
              by_cases h : i.val < 143960
              case pos =>
                have hir : i = (143959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143959
              case neg =>
                have hir : i = (143960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143960
          case neg =>
            by_cases h : i.val < 143963
            case pos =>
              by_cases h : i.val < 143962
              case pos =>
                have hir : i = (143961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143961
              case neg =>
                have hir : i = (143962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143962
            case neg =>
              by_cases h : i.val < 143964
              case pos =>
                have hir : i = (143963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143963
              case neg =>
                have hir : i = (143964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143964
    case neg =>
      by_cases h : i.val < 143977
      case pos =>
        by_cases h : i.val < 143971
        case pos =>
          by_cases h : i.val < 143968
          case pos =>
            by_cases h : i.val < 143966
            case pos =>
              have hir : i = (143965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143965
            case neg =>
              by_cases h : i.val < 143967
              case pos =>
                have hir : i = (143966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143966
              case neg =>
                have hir : i = (143967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143967
          case neg =>
            by_cases h : i.val < 143969
            case pos =>
              have hir : i = (143968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143968
            case neg =>
              by_cases h : i.val < 143970
              case pos =>
                have hir : i = (143969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143969
              case neg =>
                have hir : i = (143970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143970
        case neg =>
          by_cases h : i.val < 143974
          case pos =>
            by_cases h : i.val < 143972
            case pos =>
              have hir : i = (143971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143971
            case neg =>
              by_cases h : i.val < 143973
              case pos =>
                have hir : i = (143972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143972
              case neg =>
                have hir : i = (143973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143973
          case neg =>
            by_cases h : i.val < 143975
            case pos =>
              have hir : i = (143974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143974
            case neg =>
              by_cases h : i.val < 143976
              case pos =>
                have hir : i = (143975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143975
              case neg =>
                have hir : i = (143976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143976
      case neg =>
        by_cases h : i.val < 143983
        case pos =>
          by_cases h : i.val < 143980
          case pos =>
            by_cases h : i.val < 143978
            case pos =>
              have hir : i = (143977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143977
            case neg =>
              by_cases h : i.val < 143979
              case pos =>
                have hir : i = (143978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143978
              case neg =>
                have hir : i = (143979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143979
          case neg =>
            by_cases h : i.val < 143981
            case pos =>
              have hir : i = (143980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143980
            case neg =>
              by_cases h : i.val < 143982
              case pos =>
                have hir : i = (143981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143981
              case neg =>
                have hir : i = (143982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143982
        case neg =>
          by_cases h : i.val < 143986
          case pos =>
            by_cases h : i.val < 143984
            case pos =>
              have hir : i = (143983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143983
            case neg =>
              by_cases h : i.val < 143985
              case pos =>
                have hir : i = (143984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143984
              case neg =>
                have hir : i = (143985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143985
          case neg =>
            by_cases h : i.val < 143988
            case pos =>
              by_cases h : i.val < 143987
              case pos =>
                have hir : i = (143986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143986
              case neg =>
                have hir : i = (143987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143987
            case neg =>
              by_cases h : i.val < 143989
              case pos =>
                have hir : i = (143988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143988
              case neg =>
                have hir : i = (143989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143989
  case neg =>
    by_cases h : i.val < 144015
    case pos =>
      by_cases h : i.val < 144002
      case pos =>
        by_cases h : i.val < 143996
        case pos =>
          by_cases h : i.val < 143993
          case pos =>
            by_cases h : i.val < 143991
            case pos =>
              have hir : i = (143990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143990
            case neg =>
              by_cases h : i.val < 143992
              case pos =>
                have hir : i = (143991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143991
              case neg =>
                have hir : i = (143992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143992
          case neg =>
            by_cases h : i.val < 143994
            case pos =>
              have hir : i = (143993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143993
            case neg =>
              by_cases h : i.val < 143995
              case pos =>
                have hir : i = (143994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143994
              case neg =>
                have hir : i = (143995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143995
        case neg =>
          by_cases h : i.val < 143999
          case pos =>
            by_cases h : i.val < 143997
            case pos =>
              have hir : i = (143996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143996
            case neg =>
              by_cases h : i.val < 143998
              case pos =>
                have hir : i = (143997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143997
              case neg =>
                have hir : i = (143998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143998
          case neg =>
            by_cases h : i.val < 144000
            case pos =>
              have hir : i = (143999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143999
            case neg =>
              by_cases h : i.val < 144001
              case pos =>
                have hir : i = (144000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144000
              case neg =>
                have hir : i = (144001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144001
      case neg =>
        by_cases h : i.val < 144008
        case pos =>
          by_cases h : i.val < 144005
          case pos =>
            by_cases h : i.val < 144003
            case pos =>
              have hir : i = (144002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144002
            case neg =>
              by_cases h : i.val < 144004
              case pos =>
                have hir : i = (144003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144003
              case neg =>
                have hir : i = (144004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144004
          case neg =>
            by_cases h : i.val < 144006
            case pos =>
              have hir : i = (144005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144005
            case neg =>
              by_cases h : i.val < 144007
              case pos =>
                have hir : i = (144006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144006
              case neg =>
                have hir : i = (144007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144007
        case neg =>
          by_cases h : i.val < 144011
          case pos =>
            by_cases h : i.val < 144009
            case pos =>
              have hir : i = (144008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144008
            case neg =>
              by_cases h : i.val < 144010
              case pos =>
                have hir : i = (144009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144009
              case neg =>
                have hir : i = (144010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144010
          case neg =>
            by_cases h : i.val < 144013
            case pos =>
              by_cases h : i.val < 144012
              case pos =>
                have hir : i = (144011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144011
              case neg =>
                have hir : i = (144012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144012
            case neg =>
              by_cases h : i.val < 144014
              case pos =>
                have hir : i = (144013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144013
              case neg =>
                have hir : i = (144014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144014
    case neg =>
      by_cases h : i.val < 144027
      case pos =>
        by_cases h : i.val < 144021
        case pos =>
          by_cases h : i.val < 144018
          case pos =>
            by_cases h : i.val < 144016
            case pos =>
              have hir : i = (144015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144015
            case neg =>
              by_cases h : i.val < 144017
              case pos =>
                have hir : i = (144016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144016
              case neg =>
                have hir : i = (144017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144017
          case neg =>
            by_cases h : i.val < 144019
            case pos =>
              have hir : i = (144018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144018
            case neg =>
              by_cases h : i.val < 144020
              case pos =>
                have hir : i = (144019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144019
              case neg =>
                have hir : i = (144020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144020
        case neg =>
          by_cases h : i.val < 144024
          case pos =>
            by_cases h : i.val < 144022
            case pos =>
              have hir : i = (144021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144021
            case neg =>
              by_cases h : i.val < 144023
              case pos =>
                have hir : i = (144022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144022
              case neg =>
                have hir : i = (144023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144023
          case neg =>
            by_cases h : i.val < 144025
            case pos =>
              have hir : i = (144024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144024
            case neg =>
              by_cases h : i.val < 144026
              case pos =>
                have hir : i = (144025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144025
              case neg =>
                have hir : i = (144026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144026
      case neg =>
        by_cases h : i.val < 144033
        case pos =>
          by_cases h : i.val < 144030
          case pos =>
            by_cases h : i.val < 144028
            case pos =>
              have hir : i = (144027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144027
            case neg =>
              by_cases h : i.val < 144029
              case pos =>
                have hir : i = (144028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144028
              case neg =>
                have hir : i = (144029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144029
          case neg =>
            by_cases h : i.val < 144031
            case pos =>
              have hir : i = (144030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144030
            case neg =>
              by_cases h : i.val < 144032
              case pos =>
                have hir : i = (144031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144031
              case neg =>
                have hir : i = (144032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144032
        case neg =>
          by_cases h : i.val < 144036
          case pos =>
            by_cases h : i.val < 144034
            case pos =>
              have hir : i = (144033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144033
            case neg =>
              by_cases h : i.val < 144035
              case pos =>
                have hir : i = (144034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144034
              case neg =>
                have hir : i = (144035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144035
          case neg =>
            by_cases h : i.val < 144038
            case pos =>
              by_cases h : i.val < 144037
              case pos =>
                have hir : i = (144036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144036
              case neg =>
                have hir : i = (144037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144037
            case neg =>
              by_cases h : i.val < 144039
              case pos =>
                have hir : i = (144038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144038
              case neg =>
                have hir : i = (144039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I103

/-- The complete scalar relation interval [144040,144140). -/
theorem I104 (i : Fin 149155) (hlo : 144040 ≤ i.val) (hhi : i.val < 144140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 144090
  case pos =>
    by_cases h : i.val < 144065
    case pos =>
      by_cases h : i.val < 144052
      case pos =>
        by_cases h : i.val < 144046
        case pos =>
          by_cases h : i.val < 144043
          case pos =>
            by_cases h : i.val < 144041
            case pos =>
              have hir : i = (144040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144040
            case neg =>
              by_cases h : i.val < 144042
              case pos =>
                have hir : i = (144041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144041
              case neg =>
                have hir : i = (144042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144042
          case neg =>
            by_cases h : i.val < 144044
            case pos =>
              have hir : i = (144043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144043
            case neg =>
              by_cases h : i.val < 144045
              case pos =>
                have hir : i = (144044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144044
              case neg =>
                have hir : i = (144045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144045
        case neg =>
          by_cases h : i.val < 144049
          case pos =>
            by_cases h : i.val < 144047
            case pos =>
              have hir : i = (144046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144046
            case neg =>
              by_cases h : i.val < 144048
              case pos =>
                have hir : i = (144047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144047
              case neg =>
                have hir : i = (144048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144048
          case neg =>
            by_cases h : i.val < 144050
            case pos =>
              have hir : i = (144049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144049
            case neg =>
              by_cases h : i.val < 144051
              case pos =>
                have hir : i = (144050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144050
              case neg =>
                have hir : i = (144051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144051
      case neg =>
        by_cases h : i.val < 144058
        case pos =>
          by_cases h : i.val < 144055
          case pos =>
            by_cases h : i.val < 144053
            case pos =>
              have hir : i = (144052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144052
            case neg =>
              by_cases h : i.val < 144054
              case pos =>
                have hir : i = (144053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144053
              case neg =>
                have hir : i = (144054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144054
          case neg =>
            by_cases h : i.val < 144056
            case pos =>
              have hir : i = (144055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144055
            case neg =>
              by_cases h : i.val < 144057
              case pos =>
                have hir : i = (144056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144056
              case neg =>
                have hir : i = (144057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144057
        case neg =>
          by_cases h : i.val < 144061
          case pos =>
            by_cases h : i.val < 144059
            case pos =>
              have hir : i = (144058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144058
            case neg =>
              by_cases h : i.val < 144060
              case pos =>
                have hir : i = (144059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144059
              case neg =>
                have hir : i = (144060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144060
          case neg =>
            by_cases h : i.val < 144063
            case pos =>
              by_cases h : i.val < 144062
              case pos =>
                have hir : i = (144061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144061
              case neg =>
                have hir : i = (144062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144062
            case neg =>
              by_cases h : i.val < 144064
              case pos =>
                have hir : i = (144063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144063
              case neg =>
                have hir : i = (144064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144064
    case neg =>
      by_cases h : i.val < 144077
      case pos =>
        by_cases h : i.val < 144071
        case pos =>
          by_cases h : i.val < 144068
          case pos =>
            by_cases h : i.val < 144066
            case pos =>
              have hir : i = (144065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144065
            case neg =>
              by_cases h : i.val < 144067
              case pos =>
                have hir : i = (144066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144066
              case neg =>
                have hir : i = (144067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144067
          case neg =>
            by_cases h : i.val < 144069
            case pos =>
              have hir : i = (144068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144068
            case neg =>
              by_cases h : i.val < 144070
              case pos =>
                have hir : i = (144069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144069
              case neg =>
                have hir : i = (144070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144070
        case neg =>
          by_cases h : i.val < 144074
          case pos =>
            by_cases h : i.val < 144072
            case pos =>
              have hir : i = (144071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144071
            case neg =>
              by_cases h : i.val < 144073
              case pos =>
                have hir : i = (144072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144072
              case neg =>
                have hir : i = (144073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144073
          case neg =>
            by_cases h : i.val < 144075
            case pos =>
              have hir : i = (144074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144074
            case neg =>
              by_cases h : i.val < 144076
              case pos =>
                have hir : i = (144075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144075
              case neg =>
                have hir : i = (144076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144076
      case neg =>
        by_cases h : i.val < 144083
        case pos =>
          by_cases h : i.val < 144080
          case pos =>
            by_cases h : i.val < 144078
            case pos =>
              have hir : i = (144077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144077
            case neg =>
              by_cases h : i.val < 144079
              case pos =>
                have hir : i = (144078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144078
              case neg =>
                have hir : i = (144079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144079
          case neg =>
            by_cases h : i.val < 144081
            case pos =>
              have hir : i = (144080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144080
            case neg =>
              by_cases h : i.val < 144082
              case pos =>
                have hir : i = (144081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144081
              case neg =>
                have hir : i = (144082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144082
        case neg =>
          by_cases h : i.val < 144086
          case pos =>
            by_cases h : i.val < 144084
            case pos =>
              have hir : i = (144083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144083
            case neg =>
              by_cases h : i.val < 144085
              case pos =>
                have hir : i = (144084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144084
              case neg =>
                have hir : i = (144085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144085
          case neg =>
            by_cases h : i.val < 144088
            case pos =>
              by_cases h : i.val < 144087
              case pos =>
                have hir : i = (144086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144086
              case neg =>
                have hir : i = (144087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144087
            case neg =>
              by_cases h : i.val < 144089
              case pos =>
                have hir : i = (144088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144088
              case neg =>
                have hir : i = (144089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144089
  case neg =>
    by_cases h : i.val < 144115
    case pos =>
      by_cases h : i.val < 144102
      case pos =>
        by_cases h : i.val < 144096
        case pos =>
          by_cases h : i.val < 144093
          case pos =>
            by_cases h : i.val < 144091
            case pos =>
              have hir : i = (144090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144090
            case neg =>
              by_cases h : i.val < 144092
              case pos =>
                have hir : i = (144091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144091
              case neg =>
                have hir : i = (144092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144092
          case neg =>
            by_cases h : i.val < 144094
            case pos =>
              have hir : i = (144093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144093
            case neg =>
              by_cases h : i.val < 144095
              case pos =>
                have hir : i = (144094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144094
              case neg =>
                have hir : i = (144095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144095
        case neg =>
          by_cases h : i.val < 144099
          case pos =>
            by_cases h : i.val < 144097
            case pos =>
              have hir : i = (144096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144096
            case neg =>
              by_cases h : i.val < 144098
              case pos =>
                have hir : i = (144097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144097
              case neg =>
                have hir : i = (144098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144098
          case neg =>
            by_cases h : i.val < 144100
            case pos =>
              have hir : i = (144099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144099
            case neg =>
              by_cases h : i.val < 144101
              case pos =>
                have hir : i = (144100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144100
              case neg =>
                have hir : i = (144101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144101
      case neg =>
        by_cases h : i.val < 144108
        case pos =>
          by_cases h : i.val < 144105
          case pos =>
            by_cases h : i.val < 144103
            case pos =>
              have hir : i = (144102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144102
            case neg =>
              by_cases h : i.val < 144104
              case pos =>
                have hir : i = (144103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144103
              case neg =>
                have hir : i = (144104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144104
          case neg =>
            by_cases h : i.val < 144106
            case pos =>
              have hir : i = (144105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144105
            case neg =>
              by_cases h : i.val < 144107
              case pos =>
                have hir : i = (144106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144106
              case neg =>
                have hir : i = (144107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144107
        case neg =>
          by_cases h : i.val < 144111
          case pos =>
            by_cases h : i.val < 144109
            case pos =>
              have hir : i = (144108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144108
            case neg =>
              by_cases h : i.val < 144110
              case pos =>
                have hir : i = (144109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144109
              case neg =>
                have hir : i = (144110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144110
          case neg =>
            by_cases h : i.val < 144113
            case pos =>
              by_cases h : i.val < 144112
              case pos =>
                have hir : i = (144111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144111
              case neg =>
                have hir : i = (144112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144112
            case neg =>
              by_cases h : i.val < 144114
              case pos =>
                have hir : i = (144113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144113
              case neg =>
                have hir : i = (144114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144114
    case neg =>
      by_cases h : i.val < 144127
      case pos =>
        by_cases h : i.val < 144121
        case pos =>
          by_cases h : i.val < 144118
          case pos =>
            by_cases h : i.val < 144116
            case pos =>
              have hir : i = (144115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144115
            case neg =>
              by_cases h : i.val < 144117
              case pos =>
                have hir : i = (144116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144116
              case neg =>
                have hir : i = (144117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144117
          case neg =>
            by_cases h : i.val < 144119
            case pos =>
              have hir : i = (144118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144118
            case neg =>
              by_cases h : i.val < 144120
              case pos =>
                have hir : i = (144119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144119
              case neg =>
                have hir : i = (144120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144120
        case neg =>
          by_cases h : i.val < 144124
          case pos =>
            by_cases h : i.val < 144122
            case pos =>
              have hir : i = (144121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144121
            case neg =>
              by_cases h : i.val < 144123
              case pos =>
                have hir : i = (144122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144122
              case neg =>
                have hir : i = (144123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144123
          case neg =>
            by_cases h : i.val < 144125
            case pos =>
              have hir : i = (144124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144124
            case neg =>
              by_cases h : i.val < 144126
              case pos =>
                have hir : i = (144125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144125
              case neg =>
                have hir : i = (144126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144126
      case neg =>
        by_cases h : i.val < 144133
        case pos =>
          by_cases h : i.val < 144130
          case pos =>
            by_cases h : i.val < 144128
            case pos =>
              have hir : i = (144127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144127
            case neg =>
              by_cases h : i.val < 144129
              case pos =>
                have hir : i = (144128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144128
              case neg =>
                have hir : i = (144129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144129
          case neg =>
            by_cases h : i.val < 144131
            case pos =>
              have hir : i = (144130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144130
            case neg =>
              by_cases h : i.val < 144132
              case pos =>
                have hir : i = (144131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144131
              case neg =>
                have hir : i = (144132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144132
        case neg =>
          by_cases h : i.val < 144136
          case pos =>
            by_cases h : i.val < 144134
            case pos =>
              have hir : i = (144133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144133
            case neg =>
              by_cases h : i.val < 144135
              case pos =>
                have hir : i = (144134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144134
              case neg =>
                have hir : i = (144135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144135
          case neg =>
            by_cases h : i.val < 144138
            case pos =>
              by_cases h : i.val < 144137
              case pos =>
                have hir : i = (144136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144136
              case neg =>
                have hir : i = (144137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144137
            case neg =>
              by_cases h : i.val < 144139
              case pos =>
                have hir : i = (144138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144138
              case neg =>
                have hir : i = (144139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I104

/-- The complete scalar relation interval [144140,144240). -/
theorem I105 (i : Fin 149155) (hlo : 144140 ≤ i.val) (hhi : i.val < 144240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 144190
  case pos =>
    by_cases h : i.val < 144165
    case pos =>
      by_cases h : i.val < 144152
      case pos =>
        by_cases h : i.val < 144146
        case pos =>
          by_cases h : i.val < 144143
          case pos =>
            by_cases h : i.val < 144141
            case pos =>
              have hir : i = (144140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144140
            case neg =>
              by_cases h : i.val < 144142
              case pos =>
                have hir : i = (144141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144141
              case neg =>
                have hir : i = (144142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144142
          case neg =>
            by_cases h : i.val < 144144
            case pos =>
              have hir : i = (144143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144143
            case neg =>
              by_cases h : i.val < 144145
              case pos =>
                have hir : i = (144144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144144
              case neg =>
                have hir : i = (144145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144145
        case neg =>
          by_cases h : i.val < 144149
          case pos =>
            by_cases h : i.val < 144147
            case pos =>
              have hir : i = (144146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144146
            case neg =>
              by_cases h : i.val < 144148
              case pos =>
                have hir : i = (144147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144147
              case neg =>
                have hir : i = (144148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144148
          case neg =>
            by_cases h : i.val < 144150
            case pos =>
              have hir : i = (144149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144149
            case neg =>
              by_cases h : i.val < 144151
              case pos =>
                have hir : i = (144150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144150
              case neg =>
                have hir : i = (144151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144151
      case neg =>
        by_cases h : i.val < 144158
        case pos =>
          by_cases h : i.val < 144155
          case pos =>
            by_cases h : i.val < 144153
            case pos =>
              have hir : i = (144152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144152
            case neg =>
              by_cases h : i.val < 144154
              case pos =>
                have hir : i = (144153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144153
              case neg =>
                have hir : i = (144154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144154
          case neg =>
            by_cases h : i.val < 144156
            case pos =>
              have hir : i = (144155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144155
            case neg =>
              by_cases h : i.val < 144157
              case pos =>
                have hir : i = (144156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144156
              case neg =>
                have hir : i = (144157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144157
        case neg =>
          by_cases h : i.val < 144161
          case pos =>
            by_cases h : i.val < 144159
            case pos =>
              have hir : i = (144158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144158
            case neg =>
              by_cases h : i.val < 144160
              case pos =>
                have hir : i = (144159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144159
              case neg =>
                have hir : i = (144160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144160
          case neg =>
            by_cases h : i.val < 144163
            case pos =>
              by_cases h : i.val < 144162
              case pos =>
                have hir : i = (144161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144161
              case neg =>
                have hir : i = (144162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144162
            case neg =>
              by_cases h : i.val < 144164
              case pos =>
                have hir : i = (144163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144163
              case neg =>
                have hir : i = (144164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144164
    case neg =>
      by_cases h : i.val < 144177
      case pos =>
        by_cases h : i.val < 144171
        case pos =>
          by_cases h : i.val < 144168
          case pos =>
            by_cases h : i.val < 144166
            case pos =>
              have hir : i = (144165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144165
            case neg =>
              by_cases h : i.val < 144167
              case pos =>
                have hir : i = (144166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144166
              case neg =>
                have hir : i = (144167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144167
          case neg =>
            by_cases h : i.val < 144169
            case pos =>
              have hir : i = (144168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144168
            case neg =>
              by_cases h : i.val < 144170
              case pos =>
                have hir : i = (144169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144169
              case neg =>
                have hir : i = (144170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144170
        case neg =>
          by_cases h : i.val < 144174
          case pos =>
            by_cases h : i.val < 144172
            case pos =>
              have hir : i = (144171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144171
            case neg =>
              by_cases h : i.val < 144173
              case pos =>
                have hir : i = (144172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144172
              case neg =>
                have hir : i = (144173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144173
          case neg =>
            by_cases h : i.val < 144175
            case pos =>
              have hir : i = (144174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144174
            case neg =>
              by_cases h : i.val < 144176
              case pos =>
                have hir : i = (144175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144175
              case neg =>
                have hir : i = (144176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144176
      case neg =>
        by_cases h : i.val < 144183
        case pos =>
          by_cases h : i.val < 144180
          case pos =>
            by_cases h : i.val < 144178
            case pos =>
              have hir : i = (144177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144177
            case neg =>
              by_cases h : i.val < 144179
              case pos =>
                have hir : i = (144178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144178
              case neg =>
                have hir : i = (144179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144179
          case neg =>
            by_cases h : i.val < 144181
            case pos =>
              have hir : i = (144180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144180
            case neg =>
              by_cases h : i.val < 144182
              case pos =>
                have hir : i = (144181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144181
              case neg =>
                have hir : i = (144182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144182
        case neg =>
          by_cases h : i.val < 144186
          case pos =>
            by_cases h : i.val < 144184
            case pos =>
              have hir : i = (144183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144183
            case neg =>
              by_cases h : i.val < 144185
              case pos =>
                have hir : i = (144184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144184
              case neg =>
                have hir : i = (144185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144185
          case neg =>
            by_cases h : i.val < 144188
            case pos =>
              by_cases h : i.val < 144187
              case pos =>
                have hir : i = (144186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144186
              case neg =>
                have hir : i = (144187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144187
            case neg =>
              by_cases h : i.val < 144189
              case pos =>
                have hir : i = (144188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144188
              case neg =>
                have hir : i = (144189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144189
  case neg =>
    by_cases h : i.val < 144215
    case pos =>
      by_cases h : i.val < 144202
      case pos =>
        by_cases h : i.val < 144196
        case pos =>
          by_cases h : i.val < 144193
          case pos =>
            by_cases h : i.val < 144191
            case pos =>
              have hir : i = (144190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144190
            case neg =>
              by_cases h : i.val < 144192
              case pos =>
                have hir : i = (144191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144191
              case neg =>
                have hir : i = (144192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144192
          case neg =>
            by_cases h : i.val < 144194
            case pos =>
              have hir : i = (144193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144193
            case neg =>
              by_cases h : i.val < 144195
              case pos =>
                have hir : i = (144194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144194
              case neg =>
                have hir : i = (144195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144195
        case neg =>
          by_cases h : i.val < 144199
          case pos =>
            by_cases h : i.val < 144197
            case pos =>
              have hir : i = (144196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144196
            case neg =>
              by_cases h : i.val < 144198
              case pos =>
                have hir : i = (144197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144197
              case neg =>
                have hir : i = (144198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144198
          case neg =>
            by_cases h : i.val < 144200
            case pos =>
              have hir : i = (144199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144199
            case neg =>
              by_cases h : i.val < 144201
              case pos =>
                have hir : i = (144200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144200
              case neg =>
                have hir : i = (144201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144201
      case neg =>
        by_cases h : i.val < 144208
        case pos =>
          by_cases h : i.val < 144205
          case pos =>
            by_cases h : i.val < 144203
            case pos =>
              have hir : i = (144202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144202
            case neg =>
              by_cases h : i.val < 144204
              case pos =>
                have hir : i = (144203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144203
              case neg =>
                have hir : i = (144204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144204
          case neg =>
            by_cases h : i.val < 144206
            case pos =>
              have hir : i = (144205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144205
            case neg =>
              by_cases h : i.val < 144207
              case pos =>
                have hir : i = (144206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144206
              case neg =>
                have hir : i = (144207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144207
        case neg =>
          by_cases h : i.val < 144211
          case pos =>
            by_cases h : i.val < 144209
            case pos =>
              have hir : i = (144208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144208
            case neg =>
              by_cases h : i.val < 144210
              case pos =>
                have hir : i = (144209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144209
              case neg =>
                have hir : i = (144210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144210
          case neg =>
            by_cases h : i.val < 144213
            case pos =>
              by_cases h : i.val < 144212
              case pos =>
                have hir : i = (144211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144211
              case neg =>
                have hir : i = (144212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144212
            case neg =>
              by_cases h : i.val < 144214
              case pos =>
                have hir : i = (144213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144213
              case neg =>
                have hir : i = (144214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144214
    case neg =>
      by_cases h : i.val < 144227
      case pos =>
        by_cases h : i.val < 144221
        case pos =>
          by_cases h : i.val < 144218
          case pos =>
            by_cases h : i.val < 144216
            case pos =>
              have hir : i = (144215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144215
            case neg =>
              by_cases h : i.val < 144217
              case pos =>
                have hir : i = (144216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144216
              case neg =>
                have hir : i = (144217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144217
          case neg =>
            by_cases h : i.val < 144219
            case pos =>
              have hir : i = (144218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144218
            case neg =>
              by_cases h : i.val < 144220
              case pos =>
                have hir : i = (144219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144219
              case neg =>
                have hir : i = (144220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144220
        case neg =>
          by_cases h : i.val < 144224
          case pos =>
            by_cases h : i.val < 144222
            case pos =>
              have hir : i = (144221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144221
            case neg =>
              by_cases h : i.val < 144223
              case pos =>
                have hir : i = (144222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144222
              case neg =>
                have hir : i = (144223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144223
          case neg =>
            by_cases h : i.val < 144225
            case pos =>
              have hir : i = (144224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144224
            case neg =>
              by_cases h : i.val < 144226
              case pos =>
                have hir : i = (144225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144225
              case neg =>
                have hir : i = (144226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144226
      case neg =>
        by_cases h : i.val < 144233
        case pos =>
          by_cases h : i.val < 144230
          case pos =>
            by_cases h : i.val < 144228
            case pos =>
              have hir : i = (144227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144227
            case neg =>
              by_cases h : i.val < 144229
              case pos =>
                have hir : i = (144228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144228
              case neg =>
                have hir : i = (144229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144229
          case neg =>
            by_cases h : i.val < 144231
            case pos =>
              have hir : i = (144230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144230
            case neg =>
              by_cases h : i.val < 144232
              case pos =>
                have hir : i = (144231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144231
              case neg =>
                have hir : i = (144232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144232
        case neg =>
          by_cases h : i.val < 144236
          case pos =>
            by_cases h : i.val < 144234
            case pos =>
              have hir : i = (144233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144233
            case neg =>
              by_cases h : i.val < 144235
              case pos =>
                have hir : i = (144234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144234
              case neg =>
                have hir : i = (144235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144235
          case neg =>
            by_cases h : i.val < 144238
            case pos =>
              by_cases h : i.val < 144237
              case pos =>
                have hir : i = (144236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144236
              case neg =>
                have hir : i = (144237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144237
            case neg =>
              by_cases h : i.val < 144239
              case pos =>
                have hir : i = (144238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144238
              case neg =>
                have hir : i = (144239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I105

/-- The complete scalar relation interval [144240,144340). -/
theorem I106 (i : Fin 149155) (hlo : 144240 ≤ i.val) (hhi : i.val < 144340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 144290
  case pos =>
    by_cases h : i.val < 144265
    case pos =>
      by_cases h : i.val < 144252
      case pos =>
        by_cases h : i.val < 144246
        case pos =>
          by_cases h : i.val < 144243
          case pos =>
            by_cases h : i.val < 144241
            case pos =>
              have hir : i = (144240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144240
            case neg =>
              by_cases h : i.val < 144242
              case pos =>
                have hir : i = (144241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144241
              case neg =>
                have hir : i = (144242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144242
          case neg =>
            by_cases h : i.val < 144244
            case pos =>
              have hir : i = (144243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144243
            case neg =>
              by_cases h : i.val < 144245
              case pos =>
                have hir : i = (144244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144244
              case neg =>
                have hir : i = (144245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144245
        case neg =>
          by_cases h : i.val < 144249
          case pos =>
            by_cases h : i.val < 144247
            case pos =>
              have hir : i = (144246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144246
            case neg =>
              by_cases h : i.val < 144248
              case pos =>
                have hir : i = (144247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144247
              case neg =>
                have hir : i = (144248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144248
          case neg =>
            by_cases h : i.val < 144250
            case pos =>
              have hir : i = (144249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144249
            case neg =>
              by_cases h : i.val < 144251
              case pos =>
                have hir : i = (144250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144250
              case neg =>
                have hir : i = (144251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144251
      case neg =>
        by_cases h : i.val < 144258
        case pos =>
          by_cases h : i.val < 144255
          case pos =>
            by_cases h : i.val < 144253
            case pos =>
              have hir : i = (144252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144252
            case neg =>
              by_cases h : i.val < 144254
              case pos =>
                have hir : i = (144253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144253
              case neg =>
                have hir : i = (144254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144254
          case neg =>
            by_cases h : i.val < 144256
            case pos =>
              have hir : i = (144255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144255
            case neg =>
              by_cases h : i.val < 144257
              case pos =>
                have hir : i = (144256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144256
              case neg =>
                have hir : i = (144257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144257
        case neg =>
          by_cases h : i.val < 144261
          case pos =>
            by_cases h : i.val < 144259
            case pos =>
              have hir : i = (144258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144258
            case neg =>
              by_cases h : i.val < 144260
              case pos =>
                have hir : i = (144259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144259
              case neg =>
                have hir : i = (144260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144260
          case neg =>
            by_cases h : i.val < 144263
            case pos =>
              by_cases h : i.val < 144262
              case pos =>
                have hir : i = (144261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144261
              case neg =>
                have hir : i = (144262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144262
            case neg =>
              by_cases h : i.val < 144264
              case pos =>
                have hir : i = (144263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144263
              case neg =>
                have hir : i = (144264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144264
    case neg =>
      by_cases h : i.val < 144277
      case pos =>
        by_cases h : i.val < 144271
        case pos =>
          by_cases h : i.val < 144268
          case pos =>
            by_cases h : i.val < 144266
            case pos =>
              have hir : i = (144265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144265
            case neg =>
              by_cases h : i.val < 144267
              case pos =>
                have hir : i = (144266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144266
              case neg =>
                have hir : i = (144267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144267
          case neg =>
            by_cases h : i.val < 144269
            case pos =>
              have hir : i = (144268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144268
            case neg =>
              by_cases h : i.val < 144270
              case pos =>
                have hir : i = (144269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144269
              case neg =>
                have hir : i = (144270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144270
        case neg =>
          by_cases h : i.val < 144274
          case pos =>
            by_cases h : i.val < 144272
            case pos =>
              have hir : i = (144271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144271
            case neg =>
              by_cases h : i.val < 144273
              case pos =>
                have hir : i = (144272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144272
              case neg =>
                have hir : i = (144273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144273
          case neg =>
            by_cases h : i.val < 144275
            case pos =>
              have hir : i = (144274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144274
            case neg =>
              by_cases h : i.val < 144276
              case pos =>
                have hir : i = (144275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144275
              case neg =>
                have hir : i = (144276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144276
      case neg =>
        by_cases h : i.val < 144283
        case pos =>
          by_cases h : i.val < 144280
          case pos =>
            by_cases h : i.val < 144278
            case pos =>
              have hir : i = (144277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144277
            case neg =>
              by_cases h : i.val < 144279
              case pos =>
                have hir : i = (144278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144278
              case neg =>
                have hir : i = (144279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144279
          case neg =>
            by_cases h : i.val < 144281
            case pos =>
              have hir : i = (144280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144280
            case neg =>
              by_cases h : i.val < 144282
              case pos =>
                have hir : i = (144281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144281
              case neg =>
                have hir : i = (144282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144282
        case neg =>
          by_cases h : i.val < 144286
          case pos =>
            by_cases h : i.val < 144284
            case pos =>
              have hir : i = (144283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144283
            case neg =>
              by_cases h : i.val < 144285
              case pos =>
                have hir : i = (144284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144284
              case neg =>
                have hir : i = (144285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144285
          case neg =>
            by_cases h : i.val < 144288
            case pos =>
              by_cases h : i.val < 144287
              case pos =>
                have hir : i = (144286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144286
              case neg =>
                have hir : i = (144287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144287
            case neg =>
              by_cases h : i.val < 144289
              case pos =>
                have hir : i = (144288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144288
              case neg =>
                have hir : i = (144289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144289
  case neg =>
    by_cases h : i.val < 144315
    case pos =>
      by_cases h : i.val < 144302
      case pos =>
        by_cases h : i.val < 144296
        case pos =>
          by_cases h : i.val < 144293
          case pos =>
            by_cases h : i.val < 144291
            case pos =>
              have hir : i = (144290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144290
            case neg =>
              by_cases h : i.val < 144292
              case pos =>
                have hir : i = (144291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144291
              case neg =>
                have hir : i = (144292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144292
          case neg =>
            by_cases h : i.val < 144294
            case pos =>
              have hir : i = (144293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144293
            case neg =>
              by_cases h : i.val < 144295
              case pos =>
                have hir : i = (144294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144294
              case neg =>
                have hir : i = (144295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144295
        case neg =>
          by_cases h : i.val < 144299
          case pos =>
            by_cases h : i.val < 144297
            case pos =>
              have hir : i = (144296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144296
            case neg =>
              by_cases h : i.val < 144298
              case pos =>
                have hir : i = (144297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144297
              case neg =>
                have hir : i = (144298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144298
          case neg =>
            by_cases h : i.val < 144300
            case pos =>
              have hir : i = (144299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144299
            case neg =>
              by_cases h : i.val < 144301
              case pos =>
                have hir : i = (144300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144300
              case neg =>
                have hir : i = (144301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144301
      case neg =>
        by_cases h : i.val < 144308
        case pos =>
          by_cases h : i.val < 144305
          case pos =>
            by_cases h : i.val < 144303
            case pos =>
              have hir : i = (144302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144302
            case neg =>
              by_cases h : i.val < 144304
              case pos =>
                have hir : i = (144303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144303
              case neg =>
                have hir : i = (144304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144304
          case neg =>
            by_cases h : i.val < 144306
            case pos =>
              have hir : i = (144305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144305
            case neg =>
              by_cases h : i.val < 144307
              case pos =>
                have hir : i = (144306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144306
              case neg =>
                have hir : i = (144307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144307
        case neg =>
          by_cases h : i.val < 144311
          case pos =>
            by_cases h : i.val < 144309
            case pos =>
              have hir : i = (144308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144308
            case neg =>
              by_cases h : i.val < 144310
              case pos =>
                have hir : i = (144309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144309
              case neg =>
                have hir : i = (144310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144310
          case neg =>
            by_cases h : i.val < 144313
            case pos =>
              by_cases h : i.val < 144312
              case pos =>
                have hir : i = (144311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144311
              case neg =>
                have hir : i = (144312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144312
            case neg =>
              by_cases h : i.val < 144314
              case pos =>
                have hir : i = (144313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144313
              case neg =>
                have hir : i = (144314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144314
    case neg =>
      by_cases h : i.val < 144327
      case pos =>
        by_cases h : i.val < 144321
        case pos =>
          by_cases h : i.val < 144318
          case pos =>
            by_cases h : i.val < 144316
            case pos =>
              have hir : i = (144315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144315
            case neg =>
              by_cases h : i.val < 144317
              case pos =>
                have hir : i = (144316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144316
              case neg =>
                have hir : i = (144317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144317
          case neg =>
            by_cases h : i.val < 144319
            case pos =>
              have hir : i = (144318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144318
            case neg =>
              by_cases h : i.val < 144320
              case pos =>
                have hir : i = (144319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144319
              case neg =>
                have hir : i = (144320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144320
        case neg =>
          by_cases h : i.val < 144324
          case pos =>
            by_cases h : i.val < 144322
            case pos =>
              have hir : i = (144321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144321
            case neg =>
              by_cases h : i.val < 144323
              case pos =>
                have hir : i = (144322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144322
              case neg =>
                have hir : i = (144323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144323
          case neg =>
            by_cases h : i.val < 144325
            case pos =>
              have hir : i = (144324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144324
            case neg =>
              by_cases h : i.val < 144326
              case pos =>
                have hir : i = (144325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144325
              case neg =>
                have hir : i = (144326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144326
      case neg =>
        by_cases h : i.val < 144333
        case pos =>
          by_cases h : i.val < 144330
          case pos =>
            by_cases h : i.val < 144328
            case pos =>
              have hir : i = (144327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144327
            case neg =>
              by_cases h : i.val < 144329
              case pos =>
                have hir : i = (144328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144328
              case neg =>
                have hir : i = (144329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144329
          case neg =>
            by_cases h : i.val < 144331
            case pos =>
              have hir : i = (144330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144330
            case neg =>
              by_cases h : i.val < 144332
              case pos =>
                have hir : i = (144331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144331
              case neg =>
                have hir : i = (144332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144332
        case neg =>
          by_cases h : i.val < 144336
          case pos =>
            by_cases h : i.val < 144334
            case pos =>
              have hir : i = (144333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144333
            case neg =>
              by_cases h : i.val < 144335
              case pos =>
                have hir : i = (144334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144334
              case neg =>
                have hir : i = (144335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144335
          case neg =>
            by_cases h : i.val < 144338
            case pos =>
              by_cases h : i.val < 144337
              case pos =>
                have hir : i = (144336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144336
              case neg =>
                have hir : i = (144337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144337
            case neg =>
              by_cases h : i.val < 144339
              case pos =>
                have hir : i = (144338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144338
              case neg =>
                have hir : i = (144339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I106

/-- The complete scalar relation interval [144340,144440). -/
theorem I107 (i : Fin 149155) (hlo : 144340 ≤ i.val) (hhi : i.val < 144440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 144390
  case pos =>
    by_cases h : i.val < 144365
    case pos =>
      by_cases h : i.val < 144352
      case pos =>
        by_cases h : i.val < 144346
        case pos =>
          by_cases h : i.val < 144343
          case pos =>
            by_cases h : i.val < 144341
            case pos =>
              have hir : i = (144340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144340
            case neg =>
              by_cases h : i.val < 144342
              case pos =>
                have hir : i = (144341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144341
              case neg =>
                have hir : i = (144342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144342
          case neg =>
            by_cases h : i.val < 144344
            case pos =>
              have hir : i = (144343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144343
            case neg =>
              by_cases h : i.val < 144345
              case pos =>
                have hir : i = (144344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144344
              case neg =>
                have hir : i = (144345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144345
        case neg =>
          by_cases h : i.val < 144349
          case pos =>
            by_cases h : i.val < 144347
            case pos =>
              have hir : i = (144346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144346
            case neg =>
              by_cases h : i.val < 144348
              case pos =>
                have hir : i = (144347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144347
              case neg =>
                have hir : i = (144348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144348
          case neg =>
            by_cases h : i.val < 144350
            case pos =>
              have hir : i = (144349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144349
            case neg =>
              by_cases h : i.val < 144351
              case pos =>
                have hir : i = (144350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144350
              case neg =>
                have hir : i = (144351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144351
      case neg =>
        by_cases h : i.val < 144358
        case pos =>
          by_cases h : i.val < 144355
          case pos =>
            by_cases h : i.val < 144353
            case pos =>
              have hir : i = (144352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144352
            case neg =>
              by_cases h : i.val < 144354
              case pos =>
                have hir : i = (144353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144353
              case neg =>
                have hir : i = (144354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144354
          case neg =>
            by_cases h : i.val < 144356
            case pos =>
              have hir : i = (144355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144355
            case neg =>
              by_cases h : i.val < 144357
              case pos =>
                have hir : i = (144356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144356
              case neg =>
                have hir : i = (144357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144357
        case neg =>
          by_cases h : i.val < 144361
          case pos =>
            by_cases h : i.val < 144359
            case pos =>
              have hir : i = (144358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144358
            case neg =>
              by_cases h : i.val < 144360
              case pos =>
                have hir : i = (144359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144359
              case neg =>
                have hir : i = (144360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144360
          case neg =>
            by_cases h : i.val < 144363
            case pos =>
              by_cases h : i.val < 144362
              case pos =>
                have hir : i = (144361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144361
              case neg =>
                have hir : i = (144362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144362
            case neg =>
              by_cases h : i.val < 144364
              case pos =>
                have hir : i = (144363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144363
              case neg =>
                have hir : i = (144364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144364
    case neg =>
      by_cases h : i.val < 144377
      case pos =>
        by_cases h : i.val < 144371
        case pos =>
          by_cases h : i.val < 144368
          case pos =>
            by_cases h : i.val < 144366
            case pos =>
              have hir : i = (144365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144365
            case neg =>
              by_cases h : i.val < 144367
              case pos =>
                have hir : i = (144366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144366
              case neg =>
                have hir : i = (144367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144367
          case neg =>
            by_cases h : i.val < 144369
            case pos =>
              have hir : i = (144368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144368
            case neg =>
              by_cases h : i.val < 144370
              case pos =>
                have hir : i = (144369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144369
              case neg =>
                have hir : i = (144370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144370
        case neg =>
          by_cases h : i.val < 144374
          case pos =>
            by_cases h : i.val < 144372
            case pos =>
              have hir : i = (144371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144371
            case neg =>
              by_cases h : i.val < 144373
              case pos =>
                have hir : i = (144372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144372
              case neg =>
                have hir : i = (144373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144373
          case neg =>
            by_cases h : i.val < 144375
            case pos =>
              have hir : i = (144374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144374
            case neg =>
              by_cases h : i.val < 144376
              case pos =>
                have hir : i = (144375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144375
              case neg =>
                have hir : i = (144376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144376
      case neg =>
        by_cases h : i.val < 144383
        case pos =>
          by_cases h : i.val < 144380
          case pos =>
            by_cases h : i.val < 144378
            case pos =>
              have hir : i = (144377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144377
            case neg =>
              by_cases h : i.val < 144379
              case pos =>
                have hir : i = (144378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144378
              case neg =>
                have hir : i = (144379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144379
          case neg =>
            by_cases h : i.val < 144381
            case pos =>
              have hir : i = (144380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144380
            case neg =>
              by_cases h : i.val < 144382
              case pos =>
                have hir : i = (144381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144381
              case neg =>
                have hir : i = (144382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144382
        case neg =>
          by_cases h : i.val < 144386
          case pos =>
            by_cases h : i.val < 144384
            case pos =>
              have hir : i = (144383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144383
            case neg =>
              by_cases h : i.val < 144385
              case pos =>
                have hir : i = (144384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144384
              case neg =>
                have hir : i = (144385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144385
          case neg =>
            by_cases h : i.val < 144388
            case pos =>
              by_cases h : i.val < 144387
              case pos =>
                have hir : i = (144386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144386
              case neg =>
                have hir : i = (144387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144387
            case neg =>
              by_cases h : i.val < 144389
              case pos =>
                have hir : i = (144388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144388
              case neg =>
                have hir : i = (144389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144389
  case neg =>
    by_cases h : i.val < 144415
    case pos =>
      by_cases h : i.val < 144402
      case pos =>
        by_cases h : i.val < 144396
        case pos =>
          by_cases h : i.val < 144393
          case pos =>
            by_cases h : i.val < 144391
            case pos =>
              have hir : i = (144390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144390
            case neg =>
              by_cases h : i.val < 144392
              case pos =>
                have hir : i = (144391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144391
              case neg =>
                have hir : i = (144392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144392
          case neg =>
            by_cases h : i.val < 144394
            case pos =>
              have hir : i = (144393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144393
            case neg =>
              by_cases h : i.val < 144395
              case pos =>
                have hir : i = (144394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144394
              case neg =>
                have hir : i = (144395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144395
        case neg =>
          by_cases h : i.val < 144399
          case pos =>
            by_cases h : i.val < 144397
            case pos =>
              have hir : i = (144396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144396
            case neg =>
              by_cases h : i.val < 144398
              case pos =>
                have hir : i = (144397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144397
              case neg =>
                have hir : i = (144398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144398
          case neg =>
            by_cases h : i.val < 144400
            case pos =>
              have hir : i = (144399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144399
            case neg =>
              by_cases h : i.val < 144401
              case pos =>
                have hir : i = (144400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144400
              case neg =>
                have hir : i = (144401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144401
      case neg =>
        by_cases h : i.val < 144408
        case pos =>
          by_cases h : i.val < 144405
          case pos =>
            by_cases h : i.val < 144403
            case pos =>
              have hir : i = (144402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144402
            case neg =>
              by_cases h : i.val < 144404
              case pos =>
                have hir : i = (144403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144403
              case neg =>
                have hir : i = (144404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144404
          case neg =>
            by_cases h : i.val < 144406
            case pos =>
              have hir : i = (144405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144405
            case neg =>
              by_cases h : i.val < 144407
              case pos =>
                have hir : i = (144406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144406
              case neg =>
                have hir : i = (144407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144407
        case neg =>
          by_cases h : i.val < 144411
          case pos =>
            by_cases h : i.val < 144409
            case pos =>
              have hir : i = (144408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144408
            case neg =>
              by_cases h : i.val < 144410
              case pos =>
                have hir : i = (144409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144409
              case neg =>
                have hir : i = (144410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144410
          case neg =>
            by_cases h : i.val < 144413
            case pos =>
              by_cases h : i.val < 144412
              case pos =>
                have hir : i = (144411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144411
              case neg =>
                have hir : i = (144412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144412
            case neg =>
              by_cases h : i.val < 144414
              case pos =>
                have hir : i = (144413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144413
              case neg =>
                have hir : i = (144414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144414
    case neg =>
      by_cases h : i.val < 144427
      case pos =>
        by_cases h : i.val < 144421
        case pos =>
          by_cases h : i.val < 144418
          case pos =>
            by_cases h : i.val < 144416
            case pos =>
              have hir : i = (144415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144415
            case neg =>
              by_cases h : i.val < 144417
              case pos =>
                have hir : i = (144416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144416
              case neg =>
                have hir : i = (144417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144417
          case neg =>
            by_cases h : i.val < 144419
            case pos =>
              have hir : i = (144418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144418
            case neg =>
              by_cases h : i.val < 144420
              case pos =>
                have hir : i = (144419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144419
              case neg =>
                have hir : i = (144420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144420
        case neg =>
          by_cases h : i.val < 144424
          case pos =>
            by_cases h : i.val < 144422
            case pos =>
              have hir : i = (144421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144421
            case neg =>
              by_cases h : i.val < 144423
              case pos =>
                have hir : i = (144422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144422
              case neg =>
                have hir : i = (144423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144423
          case neg =>
            by_cases h : i.val < 144425
            case pos =>
              have hir : i = (144424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144424
            case neg =>
              by_cases h : i.val < 144426
              case pos =>
                have hir : i = (144425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144425
              case neg =>
                have hir : i = (144426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144426
      case neg =>
        by_cases h : i.val < 144433
        case pos =>
          by_cases h : i.val < 144430
          case pos =>
            by_cases h : i.val < 144428
            case pos =>
              have hir : i = (144427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144427
            case neg =>
              by_cases h : i.val < 144429
              case pos =>
                have hir : i = (144428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144428
              case neg =>
                have hir : i = (144429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144429
          case neg =>
            by_cases h : i.val < 144431
            case pos =>
              have hir : i = (144430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144430
            case neg =>
              by_cases h : i.val < 144432
              case pos =>
                have hir : i = (144431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144431
              case neg =>
                have hir : i = (144432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144432
        case neg =>
          by_cases h : i.val < 144436
          case pos =>
            by_cases h : i.val < 144434
            case pos =>
              have hir : i = (144433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144433
            case neg =>
              by_cases h : i.val < 144435
              case pos =>
                have hir : i = (144434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144434
              case neg =>
                have hir : i = (144435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144435
          case neg =>
            by_cases h : i.val < 144438
            case pos =>
              by_cases h : i.val < 144437
              case pos =>
                have hir : i = (144436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144436
              case neg =>
                have hir : i = (144437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144437
            case neg =>
              by_cases h : i.val < 144439
              case pos =>
                have hir : i = (144438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144438
              case neg =>
                have hir : i = (144439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I107

/-- The complete scalar relation interval [144440,144540). -/
theorem I108 (i : Fin 149155) (hlo : 144440 ≤ i.val) (hhi : i.val < 144540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 144490
  case pos =>
    by_cases h : i.val < 144465
    case pos =>
      by_cases h : i.val < 144452
      case pos =>
        by_cases h : i.val < 144446
        case pos =>
          by_cases h : i.val < 144443
          case pos =>
            by_cases h : i.val < 144441
            case pos =>
              have hir : i = (144440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144440
            case neg =>
              by_cases h : i.val < 144442
              case pos =>
                have hir : i = (144441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144441
              case neg =>
                have hir : i = (144442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144442
          case neg =>
            by_cases h : i.val < 144444
            case pos =>
              have hir : i = (144443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144443
            case neg =>
              by_cases h : i.val < 144445
              case pos =>
                have hir : i = (144444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144444
              case neg =>
                have hir : i = (144445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144445
        case neg =>
          by_cases h : i.val < 144449
          case pos =>
            by_cases h : i.val < 144447
            case pos =>
              have hir : i = (144446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144446
            case neg =>
              by_cases h : i.val < 144448
              case pos =>
                have hir : i = (144447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144447
              case neg =>
                have hir : i = (144448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144448
          case neg =>
            by_cases h : i.val < 144450
            case pos =>
              have hir : i = (144449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144449
            case neg =>
              by_cases h : i.val < 144451
              case pos =>
                have hir : i = (144450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144450
              case neg =>
                have hir : i = (144451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144451
      case neg =>
        by_cases h : i.val < 144458
        case pos =>
          by_cases h : i.val < 144455
          case pos =>
            by_cases h : i.val < 144453
            case pos =>
              have hir : i = (144452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144452
            case neg =>
              by_cases h : i.val < 144454
              case pos =>
                have hir : i = (144453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144453
              case neg =>
                have hir : i = (144454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144454
          case neg =>
            by_cases h : i.val < 144456
            case pos =>
              have hir : i = (144455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144455
            case neg =>
              by_cases h : i.val < 144457
              case pos =>
                have hir : i = (144456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144456
              case neg =>
                have hir : i = (144457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144457
        case neg =>
          by_cases h : i.val < 144461
          case pos =>
            by_cases h : i.val < 144459
            case pos =>
              have hir : i = (144458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144458
            case neg =>
              by_cases h : i.val < 144460
              case pos =>
                have hir : i = (144459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144459
              case neg =>
                have hir : i = (144460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144460
          case neg =>
            by_cases h : i.val < 144463
            case pos =>
              by_cases h : i.val < 144462
              case pos =>
                have hir : i = (144461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144461
              case neg =>
                have hir : i = (144462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144462
            case neg =>
              by_cases h : i.val < 144464
              case pos =>
                have hir : i = (144463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144463
              case neg =>
                have hir : i = (144464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144464
    case neg =>
      by_cases h : i.val < 144477
      case pos =>
        by_cases h : i.val < 144471
        case pos =>
          by_cases h : i.val < 144468
          case pos =>
            by_cases h : i.val < 144466
            case pos =>
              have hir : i = (144465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144465
            case neg =>
              by_cases h : i.val < 144467
              case pos =>
                have hir : i = (144466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144466
              case neg =>
                have hir : i = (144467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144467
          case neg =>
            by_cases h : i.val < 144469
            case pos =>
              have hir : i = (144468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144468
            case neg =>
              by_cases h : i.val < 144470
              case pos =>
                have hir : i = (144469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144469
              case neg =>
                have hir : i = (144470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144470
        case neg =>
          by_cases h : i.val < 144474
          case pos =>
            by_cases h : i.val < 144472
            case pos =>
              have hir : i = (144471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144471
            case neg =>
              by_cases h : i.val < 144473
              case pos =>
                have hir : i = (144472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144472
              case neg =>
                have hir : i = (144473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144473
          case neg =>
            by_cases h : i.val < 144475
            case pos =>
              have hir : i = (144474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144474
            case neg =>
              by_cases h : i.val < 144476
              case pos =>
                have hir : i = (144475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144475
              case neg =>
                have hir : i = (144476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144476
      case neg =>
        by_cases h : i.val < 144483
        case pos =>
          by_cases h : i.val < 144480
          case pos =>
            by_cases h : i.val < 144478
            case pos =>
              have hir : i = (144477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144477
            case neg =>
              by_cases h : i.val < 144479
              case pos =>
                have hir : i = (144478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144478
              case neg =>
                have hir : i = (144479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144479
          case neg =>
            by_cases h : i.val < 144481
            case pos =>
              have hir : i = (144480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144480
            case neg =>
              by_cases h : i.val < 144482
              case pos =>
                have hir : i = (144481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144481
              case neg =>
                have hir : i = (144482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144482
        case neg =>
          by_cases h : i.val < 144486
          case pos =>
            by_cases h : i.val < 144484
            case pos =>
              have hir : i = (144483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144483
            case neg =>
              by_cases h : i.val < 144485
              case pos =>
                have hir : i = (144484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144484
              case neg =>
                have hir : i = (144485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144485
          case neg =>
            by_cases h : i.val < 144488
            case pos =>
              by_cases h : i.val < 144487
              case pos =>
                have hir : i = (144486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144486
              case neg =>
                have hir : i = (144487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144487
            case neg =>
              by_cases h : i.val < 144489
              case pos =>
                have hir : i = (144488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144488
              case neg =>
                have hir : i = (144489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144489
  case neg =>
    by_cases h : i.val < 144515
    case pos =>
      by_cases h : i.val < 144502
      case pos =>
        by_cases h : i.val < 144496
        case pos =>
          by_cases h : i.val < 144493
          case pos =>
            by_cases h : i.val < 144491
            case pos =>
              have hir : i = (144490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144490
            case neg =>
              by_cases h : i.val < 144492
              case pos =>
                have hir : i = (144491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144491
              case neg =>
                have hir : i = (144492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144492
          case neg =>
            by_cases h : i.val < 144494
            case pos =>
              have hir : i = (144493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144493
            case neg =>
              by_cases h : i.val < 144495
              case pos =>
                have hir : i = (144494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144494
              case neg =>
                have hir : i = (144495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144495
        case neg =>
          by_cases h : i.val < 144499
          case pos =>
            by_cases h : i.val < 144497
            case pos =>
              have hir : i = (144496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144496
            case neg =>
              by_cases h : i.val < 144498
              case pos =>
                have hir : i = (144497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144497
              case neg =>
                have hir : i = (144498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144498
          case neg =>
            by_cases h : i.val < 144500
            case pos =>
              have hir : i = (144499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144499
            case neg =>
              by_cases h : i.val < 144501
              case pos =>
                have hir : i = (144500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144500
              case neg =>
                have hir : i = (144501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144501
      case neg =>
        by_cases h : i.val < 144508
        case pos =>
          by_cases h : i.val < 144505
          case pos =>
            by_cases h : i.val < 144503
            case pos =>
              have hir : i = (144502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144502
            case neg =>
              by_cases h : i.val < 144504
              case pos =>
                have hir : i = (144503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144503
              case neg =>
                have hir : i = (144504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144504
          case neg =>
            by_cases h : i.val < 144506
            case pos =>
              have hir : i = (144505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144505
            case neg =>
              by_cases h : i.val < 144507
              case pos =>
                have hir : i = (144506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144506
              case neg =>
                have hir : i = (144507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144507
        case neg =>
          by_cases h : i.val < 144511
          case pos =>
            by_cases h : i.val < 144509
            case pos =>
              have hir : i = (144508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144508
            case neg =>
              by_cases h : i.val < 144510
              case pos =>
                have hir : i = (144509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144509
              case neg =>
                have hir : i = (144510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144510
          case neg =>
            by_cases h : i.val < 144513
            case pos =>
              by_cases h : i.val < 144512
              case pos =>
                have hir : i = (144511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144511
              case neg =>
                have hir : i = (144512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144512
            case neg =>
              by_cases h : i.val < 144514
              case pos =>
                have hir : i = (144513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144513
              case neg =>
                have hir : i = (144514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144514
    case neg =>
      by_cases h : i.val < 144527
      case pos =>
        by_cases h : i.val < 144521
        case pos =>
          by_cases h : i.val < 144518
          case pos =>
            by_cases h : i.val < 144516
            case pos =>
              have hir : i = (144515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144515
            case neg =>
              by_cases h : i.val < 144517
              case pos =>
                have hir : i = (144516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144516
              case neg =>
                have hir : i = (144517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144517
          case neg =>
            by_cases h : i.val < 144519
            case pos =>
              have hir : i = (144518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144518
            case neg =>
              by_cases h : i.val < 144520
              case pos =>
                have hir : i = (144519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144519
              case neg =>
                have hir : i = (144520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144520
        case neg =>
          by_cases h : i.val < 144524
          case pos =>
            by_cases h : i.val < 144522
            case pos =>
              have hir : i = (144521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144521
            case neg =>
              by_cases h : i.val < 144523
              case pos =>
                have hir : i = (144522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144522
              case neg =>
                have hir : i = (144523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144523
          case neg =>
            by_cases h : i.val < 144525
            case pos =>
              have hir : i = (144524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144524
            case neg =>
              by_cases h : i.val < 144526
              case pos =>
                have hir : i = (144525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144525
              case neg =>
                have hir : i = (144526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144526
      case neg =>
        by_cases h : i.val < 144533
        case pos =>
          by_cases h : i.val < 144530
          case pos =>
            by_cases h : i.val < 144528
            case pos =>
              have hir : i = (144527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144527
            case neg =>
              by_cases h : i.val < 144529
              case pos =>
                have hir : i = (144528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144528
              case neg =>
                have hir : i = (144529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144529
          case neg =>
            by_cases h : i.val < 144531
            case pos =>
              have hir : i = (144530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144530
            case neg =>
              by_cases h : i.val < 144532
              case pos =>
                have hir : i = (144531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144531
              case neg =>
                have hir : i = (144532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144532
        case neg =>
          by_cases h : i.val < 144536
          case pos =>
            by_cases h : i.val < 144534
            case pos =>
              have hir : i = (144533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144533
            case neg =>
              by_cases h : i.val < 144535
              case pos =>
                have hir : i = (144534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144534
              case neg =>
                have hir : i = (144535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144535
          case neg =>
            by_cases h : i.val < 144538
            case pos =>
              by_cases h : i.val < 144537
              case pos =>
                have hir : i = (144536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144536
              case neg =>
                have hir : i = (144537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144537
            case neg =>
              by_cases h : i.val < 144539
              case pos =>
                have hir : i = (144538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144538
              case neg =>
                have hir : i = (144539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I108

/-- The complete scalar relation interval [144540,144640). -/
theorem I109 (i : Fin 149155) (hlo : 144540 ≤ i.val) (hhi : i.val < 144640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 144590
  case pos =>
    by_cases h : i.val < 144565
    case pos =>
      by_cases h : i.val < 144552
      case pos =>
        by_cases h : i.val < 144546
        case pos =>
          by_cases h : i.val < 144543
          case pos =>
            by_cases h : i.val < 144541
            case pos =>
              have hir : i = (144540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144540
            case neg =>
              by_cases h : i.val < 144542
              case pos =>
                have hir : i = (144541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144541
              case neg =>
                have hir : i = (144542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144542
          case neg =>
            by_cases h : i.val < 144544
            case pos =>
              have hir : i = (144543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144543
            case neg =>
              by_cases h : i.val < 144545
              case pos =>
                have hir : i = (144544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144544
              case neg =>
                have hir : i = (144545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144545
        case neg =>
          by_cases h : i.val < 144549
          case pos =>
            by_cases h : i.val < 144547
            case pos =>
              have hir : i = (144546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144546
            case neg =>
              by_cases h : i.val < 144548
              case pos =>
                have hir : i = (144547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144547
              case neg =>
                have hir : i = (144548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144548
          case neg =>
            by_cases h : i.val < 144550
            case pos =>
              have hir : i = (144549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144549
            case neg =>
              by_cases h : i.val < 144551
              case pos =>
                have hir : i = (144550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144550
              case neg =>
                have hir : i = (144551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144551
      case neg =>
        by_cases h : i.val < 144558
        case pos =>
          by_cases h : i.val < 144555
          case pos =>
            by_cases h : i.val < 144553
            case pos =>
              have hir : i = (144552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144552
            case neg =>
              by_cases h : i.val < 144554
              case pos =>
                have hir : i = (144553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144553
              case neg =>
                have hir : i = (144554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144554
          case neg =>
            by_cases h : i.val < 144556
            case pos =>
              have hir : i = (144555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144555
            case neg =>
              by_cases h : i.val < 144557
              case pos =>
                have hir : i = (144556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144556
              case neg =>
                have hir : i = (144557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144557
        case neg =>
          by_cases h : i.val < 144561
          case pos =>
            by_cases h : i.val < 144559
            case pos =>
              have hir : i = (144558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144558
            case neg =>
              by_cases h : i.val < 144560
              case pos =>
                have hir : i = (144559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144559
              case neg =>
                have hir : i = (144560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144560
          case neg =>
            by_cases h : i.val < 144563
            case pos =>
              by_cases h : i.val < 144562
              case pos =>
                have hir : i = (144561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144561
              case neg =>
                have hir : i = (144562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144562
            case neg =>
              by_cases h : i.val < 144564
              case pos =>
                have hir : i = (144563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144563
              case neg =>
                have hir : i = (144564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144564
    case neg =>
      by_cases h : i.val < 144577
      case pos =>
        by_cases h : i.val < 144571
        case pos =>
          by_cases h : i.val < 144568
          case pos =>
            by_cases h : i.val < 144566
            case pos =>
              have hir : i = (144565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144565
            case neg =>
              by_cases h : i.val < 144567
              case pos =>
                have hir : i = (144566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144566
              case neg =>
                have hir : i = (144567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144567
          case neg =>
            by_cases h : i.val < 144569
            case pos =>
              have hir : i = (144568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144568
            case neg =>
              by_cases h : i.val < 144570
              case pos =>
                have hir : i = (144569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144569
              case neg =>
                have hir : i = (144570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144570
        case neg =>
          by_cases h : i.val < 144574
          case pos =>
            by_cases h : i.val < 144572
            case pos =>
              have hir : i = (144571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144571
            case neg =>
              by_cases h : i.val < 144573
              case pos =>
                have hir : i = (144572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144572
              case neg =>
                have hir : i = (144573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144573
          case neg =>
            by_cases h : i.val < 144575
            case pos =>
              have hir : i = (144574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144574
            case neg =>
              by_cases h : i.val < 144576
              case pos =>
                have hir : i = (144575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144575
              case neg =>
                have hir : i = (144576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144576
      case neg =>
        by_cases h : i.val < 144583
        case pos =>
          by_cases h : i.val < 144580
          case pos =>
            by_cases h : i.val < 144578
            case pos =>
              have hir : i = (144577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144577
            case neg =>
              by_cases h : i.val < 144579
              case pos =>
                have hir : i = (144578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144578
              case neg =>
                have hir : i = (144579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144579
          case neg =>
            by_cases h : i.val < 144581
            case pos =>
              have hir : i = (144580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144580
            case neg =>
              by_cases h : i.val < 144582
              case pos =>
                have hir : i = (144581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144581
              case neg =>
                have hir : i = (144582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144582
        case neg =>
          by_cases h : i.val < 144586
          case pos =>
            by_cases h : i.val < 144584
            case pos =>
              have hir : i = (144583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144583
            case neg =>
              by_cases h : i.val < 144585
              case pos =>
                have hir : i = (144584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144584
              case neg =>
                have hir : i = (144585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144585
          case neg =>
            by_cases h : i.val < 144588
            case pos =>
              by_cases h : i.val < 144587
              case pos =>
                have hir : i = (144586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144586
              case neg =>
                have hir : i = (144587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144587
            case neg =>
              by_cases h : i.val < 144589
              case pos =>
                have hir : i = (144588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144588
              case neg =>
                have hir : i = (144589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144589
  case neg =>
    by_cases h : i.val < 144615
    case pos =>
      by_cases h : i.val < 144602
      case pos =>
        by_cases h : i.val < 144596
        case pos =>
          by_cases h : i.val < 144593
          case pos =>
            by_cases h : i.val < 144591
            case pos =>
              have hir : i = (144590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144590
            case neg =>
              by_cases h : i.val < 144592
              case pos =>
                have hir : i = (144591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144591
              case neg =>
                have hir : i = (144592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144592
          case neg =>
            by_cases h : i.val < 144594
            case pos =>
              have hir : i = (144593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144593
            case neg =>
              by_cases h : i.val < 144595
              case pos =>
                have hir : i = (144594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144594
              case neg =>
                have hir : i = (144595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144595
        case neg =>
          by_cases h : i.val < 144599
          case pos =>
            by_cases h : i.val < 144597
            case pos =>
              have hir : i = (144596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144596
            case neg =>
              by_cases h : i.val < 144598
              case pos =>
                have hir : i = (144597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144597
              case neg =>
                have hir : i = (144598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144598
          case neg =>
            by_cases h : i.val < 144600
            case pos =>
              have hir : i = (144599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144599
            case neg =>
              by_cases h : i.val < 144601
              case pos =>
                have hir : i = (144600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144600
              case neg =>
                have hir : i = (144601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144601
      case neg =>
        by_cases h : i.val < 144608
        case pos =>
          by_cases h : i.val < 144605
          case pos =>
            by_cases h : i.val < 144603
            case pos =>
              have hir : i = (144602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144602
            case neg =>
              by_cases h : i.val < 144604
              case pos =>
                have hir : i = (144603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144603
              case neg =>
                have hir : i = (144604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144604
          case neg =>
            by_cases h : i.val < 144606
            case pos =>
              have hir : i = (144605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144605
            case neg =>
              by_cases h : i.val < 144607
              case pos =>
                have hir : i = (144606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144606
              case neg =>
                have hir : i = (144607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144607
        case neg =>
          by_cases h : i.val < 144611
          case pos =>
            by_cases h : i.val < 144609
            case pos =>
              have hir : i = (144608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144608
            case neg =>
              by_cases h : i.val < 144610
              case pos =>
                have hir : i = (144609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144609
              case neg =>
                have hir : i = (144610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144610
          case neg =>
            by_cases h : i.val < 144613
            case pos =>
              by_cases h : i.val < 144612
              case pos =>
                have hir : i = (144611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144611
              case neg =>
                have hir : i = (144612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144612
            case neg =>
              by_cases h : i.val < 144614
              case pos =>
                have hir : i = (144613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144613
              case neg =>
                have hir : i = (144614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144614
    case neg =>
      by_cases h : i.val < 144627
      case pos =>
        by_cases h : i.val < 144621
        case pos =>
          by_cases h : i.val < 144618
          case pos =>
            by_cases h : i.val < 144616
            case pos =>
              have hir : i = (144615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144615
            case neg =>
              by_cases h : i.val < 144617
              case pos =>
                have hir : i = (144616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144616
              case neg =>
                have hir : i = (144617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144617
          case neg =>
            by_cases h : i.val < 144619
            case pos =>
              have hir : i = (144618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144618
            case neg =>
              by_cases h : i.val < 144620
              case pos =>
                have hir : i = (144619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144619
              case neg =>
                have hir : i = (144620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144620
        case neg =>
          by_cases h : i.val < 144624
          case pos =>
            by_cases h : i.val < 144622
            case pos =>
              have hir : i = (144621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144621
            case neg =>
              by_cases h : i.val < 144623
              case pos =>
                have hir : i = (144622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144622
              case neg =>
                have hir : i = (144623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144623
          case neg =>
            by_cases h : i.val < 144625
            case pos =>
              have hir : i = (144624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144624
            case neg =>
              by_cases h : i.val < 144626
              case pos =>
                have hir : i = (144625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144625
              case neg =>
                have hir : i = (144626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144626
      case neg =>
        by_cases h : i.val < 144633
        case pos =>
          by_cases h : i.val < 144630
          case pos =>
            by_cases h : i.val < 144628
            case pos =>
              have hir : i = (144627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144627
            case neg =>
              by_cases h : i.val < 144629
              case pos =>
                have hir : i = (144628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144628
              case neg =>
                have hir : i = (144629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144629
          case neg =>
            by_cases h : i.val < 144631
            case pos =>
              have hir : i = (144630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144630
            case neg =>
              by_cases h : i.val < 144632
              case pos =>
                have hir : i = (144631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144631
              case neg =>
                have hir : i = (144632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144632
        case neg =>
          by_cases h : i.val < 144636
          case pos =>
            by_cases h : i.val < 144634
            case pos =>
              have hir : i = (144633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_144633
            case neg =>
              by_cases h : i.val < 144635
              case pos =>
                have hir : i = (144634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144634
              case neg =>
                have hir : i = (144635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144635
          case neg =>
            by_cases h : i.val < 144638
            case pos =>
              by_cases h : i.val < 144637
              case pos =>
                have hir : i = (144636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144636
              case neg =>
                have hir : i = (144637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144637
            case neg =>
              by_cases h : i.val < 144639
              case pos =>
                have hir : i = (144638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144638
              case neg =>
                have hir : i = (144639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_144639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I109

end Elkies28.K28ScalarFactorization.Intervals
