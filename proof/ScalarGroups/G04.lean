import ScalarRows.H039
import ScalarRows.H040
import ScalarRows.H041
import ScalarRows.H042
import ScalarRows.H043
import ScalarRows.H044
import ScalarRows.H045
import ScalarRows.H046
import ScalarRows.H047
import ScalarRows.H048
import ScalarRows.H049

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [137640,137740). -/
theorem I040 (i : Fin 149155) (hlo : 137640 ≤ i.val) (hhi : i.val < 137740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 137690
  case pos =>
    by_cases h : i.val < 137665
    case pos =>
      by_cases h : i.val < 137652
      case pos =>
        by_cases h : i.val < 137646
        case pos =>
          by_cases h : i.val < 137643
          case pos =>
            by_cases h : i.val < 137641
            case pos =>
              have hir : i = (137640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137640
            case neg =>
              by_cases h : i.val < 137642
              case pos =>
                have hir : i = (137641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137641
              case neg =>
                have hir : i = (137642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137642
          case neg =>
            by_cases h : i.val < 137644
            case pos =>
              have hir : i = (137643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137643
            case neg =>
              by_cases h : i.val < 137645
              case pos =>
                have hir : i = (137644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137644
              case neg =>
                have hir : i = (137645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137645
        case neg =>
          by_cases h : i.val < 137649
          case pos =>
            by_cases h : i.val < 137647
            case pos =>
              have hir : i = (137646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137646
            case neg =>
              by_cases h : i.val < 137648
              case pos =>
                have hir : i = (137647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137647
              case neg =>
                have hir : i = (137648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137648
          case neg =>
            by_cases h : i.val < 137650
            case pos =>
              have hir : i = (137649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137649
            case neg =>
              by_cases h : i.val < 137651
              case pos =>
                have hir : i = (137650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137650
              case neg =>
                have hir : i = (137651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137651
      case neg =>
        by_cases h : i.val < 137658
        case pos =>
          by_cases h : i.val < 137655
          case pos =>
            by_cases h : i.val < 137653
            case pos =>
              have hir : i = (137652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137652
            case neg =>
              by_cases h : i.val < 137654
              case pos =>
                have hir : i = (137653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137653
              case neg =>
                have hir : i = (137654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137654
          case neg =>
            by_cases h : i.val < 137656
            case pos =>
              have hir : i = (137655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137655
            case neg =>
              by_cases h : i.val < 137657
              case pos =>
                have hir : i = (137656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137656
              case neg =>
                have hir : i = (137657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137657
        case neg =>
          by_cases h : i.val < 137661
          case pos =>
            by_cases h : i.val < 137659
            case pos =>
              have hir : i = (137658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137658
            case neg =>
              by_cases h : i.val < 137660
              case pos =>
                have hir : i = (137659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137659
              case neg =>
                have hir : i = (137660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137660
          case neg =>
            by_cases h : i.val < 137663
            case pos =>
              by_cases h : i.val < 137662
              case pos =>
                have hir : i = (137661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137661
              case neg =>
                have hir : i = (137662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137662
            case neg =>
              by_cases h : i.val < 137664
              case pos =>
                have hir : i = (137663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137663
              case neg =>
                have hir : i = (137664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137664
    case neg =>
      by_cases h : i.val < 137677
      case pos =>
        by_cases h : i.val < 137671
        case pos =>
          by_cases h : i.val < 137668
          case pos =>
            by_cases h : i.val < 137666
            case pos =>
              have hir : i = (137665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137665
            case neg =>
              by_cases h : i.val < 137667
              case pos =>
                have hir : i = (137666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137666
              case neg =>
                have hir : i = (137667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137667
          case neg =>
            by_cases h : i.val < 137669
            case pos =>
              have hir : i = (137668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137668
            case neg =>
              by_cases h : i.val < 137670
              case pos =>
                have hir : i = (137669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137669
              case neg =>
                have hir : i = (137670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137670
        case neg =>
          by_cases h : i.val < 137674
          case pos =>
            by_cases h : i.val < 137672
            case pos =>
              have hir : i = (137671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137671
            case neg =>
              by_cases h : i.val < 137673
              case pos =>
                have hir : i = (137672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137672
              case neg =>
                have hir : i = (137673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137673
          case neg =>
            by_cases h : i.val < 137675
            case pos =>
              have hir : i = (137674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137674
            case neg =>
              by_cases h : i.val < 137676
              case pos =>
                have hir : i = (137675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137675
              case neg =>
                have hir : i = (137676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137676
      case neg =>
        by_cases h : i.val < 137683
        case pos =>
          by_cases h : i.val < 137680
          case pos =>
            by_cases h : i.val < 137678
            case pos =>
              have hir : i = (137677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137677
            case neg =>
              by_cases h : i.val < 137679
              case pos =>
                have hir : i = (137678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137678
              case neg =>
                have hir : i = (137679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137679
          case neg =>
            by_cases h : i.val < 137681
            case pos =>
              have hir : i = (137680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137680
            case neg =>
              by_cases h : i.val < 137682
              case pos =>
                have hir : i = (137681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137681
              case neg =>
                have hir : i = (137682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137682
        case neg =>
          by_cases h : i.val < 137686
          case pos =>
            by_cases h : i.val < 137684
            case pos =>
              have hir : i = (137683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137683
            case neg =>
              by_cases h : i.val < 137685
              case pos =>
                have hir : i = (137684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137684
              case neg =>
                have hir : i = (137685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137685
          case neg =>
            by_cases h : i.val < 137688
            case pos =>
              by_cases h : i.val < 137687
              case pos =>
                have hir : i = (137686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137686
              case neg =>
                have hir : i = (137687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137687
            case neg =>
              by_cases h : i.val < 137689
              case pos =>
                have hir : i = (137688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137688
              case neg =>
                have hir : i = (137689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137689
  case neg =>
    by_cases h : i.val < 137715
    case pos =>
      by_cases h : i.val < 137702
      case pos =>
        by_cases h : i.val < 137696
        case pos =>
          by_cases h : i.val < 137693
          case pos =>
            by_cases h : i.val < 137691
            case pos =>
              have hir : i = (137690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137690
            case neg =>
              by_cases h : i.val < 137692
              case pos =>
                have hir : i = (137691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137691
              case neg =>
                have hir : i = (137692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137692
          case neg =>
            by_cases h : i.val < 137694
            case pos =>
              have hir : i = (137693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137693
            case neg =>
              by_cases h : i.val < 137695
              case pos =>
                have hir : i = (137694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137694
              case neg =>
                have hir : i = (137695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137695
        case neg =>
          by_cases h : i.val < 137699
          case pos =>
            by_cases h : i.val < 137697
            case pos =>
              have hir : i = (137696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137696
            case neg =>
              by_cases h : i.val < 137698
              case pos =>
                have hir : i = (137697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137697
              case neg =>
                have hir : i = (137698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137698
          case neg =>
            by_cases h : i.val < 137700
            case pos =>
              have hir : i = (137699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137699
            case neg =>
              by_cases h : i.val < 137701
              case pos =>
                have hir : i = (137700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137700
              case neg =>
                have hir : i = (137701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137701
      case neg =>
        by_cases h : i.val < 137708
        case pos =>
          by_cases h : i.val < 137705
          case pos =>
            by_cases h : i.val < 137703
            case pos =>
              have hir : i = (137702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137702
            case neg =>
              by_cases h : i.val < 137704
              case pos =>
                have hir : i = (137703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137703
              case neg =>
                have hir : i = (137704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137704
          case neg =>
            by_cases h : i.val < 137706
            case pos =>
              have hir : i = (137705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137705
            case neg =>
              by_cases h : i.val < 137707
              case pos =>
                have hir : i = (137706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137706
              case neg =>
                have hir : i = (137707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137707
        case neg =>
          by_cases h : i.val < 137711
          case pos =>
            by_cases h : i.val < 137709
            case pos =>
              have hir : i = (137708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137708
            case neg =>
              by_cases h : i.val < 137710
              case pos =>
                have hir : i = (137709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137709
              case neg =>
                have hir : i = (137710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137710
          case neg =>
            by_cases h : i.val < 137713
            case pos =>
              by_cases h : i.val < 137712
              case pos =>
                have hir : i = (137711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137711
              case neg =>
                have hir : i = (137712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137712
            case neg =>
              by_cases h : i.val < 137714
              case pos =>
                have hir : i = (137713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137713
              case neg =>
                have hir : i = (137714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137714
    case neg =>
      by_cases h : i.val < 137727
      case pos =>
        by_cases h : i.val < 137721
        case pos =>
          by_cases h : i.val < 137718
          case pos =>
            by_cases h : i.val < 137716
            case pos =>
              have hir : i = (137715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137715
            case neg =>
              by_cases h : i.val < 137717
              case pos =>
                have hir : i = (137716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137716
              case neg =>
                have hir : i = (137717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137717
          case neg =>
            by_cases h : i.val < 137719
            case pos =>
              have hir : i = (137718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137718
            case neg =>
              by_cases h : i.val < 137720
              case pos =>
                have hir : i = (137719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137719
              case neg =>
                have hir : i = (137720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137720
        case neg =>
          by_cases h : i.val < 137724
          case pos =>
            by_cases h : i.val < 137722
            case pos =>
              have hir : i = (137721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137721
            case neg =>
              by_cases h : i.val < 137723
              case pos =>
                have hir : i = (137722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137722
              case neg =>
                have hir : i = (137723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137723
          case neg =>
            by_cases h : i.val < 137725
            case pos =>
              have hir : i = (137724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137724
            case neg =>
              by_cases h : i.val < 137726
              case pos =>
                have hir : i = (137725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137725
              case neg =>
                have hir : i = (137726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137726
      case neg =>
        by_cases h : i.val < 137733
        case pos =>
          by_cases h : i.val < 137730
          case pos =>
            by_cases h : i.val < 137728
            case pos =>
              have hir : i = (137727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137727
            case neg =>
              by_cases h : i.val < 137729
              case pos =>
                have hir : i = (137728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137728
              case neg =>
                have hir : i = (137729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137729
          case neg =>
            by_cases h : i.val < 137731
            case pos =>
              have hir : i = (137730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137730
            case neg =>
              by_cases h : i.val < 137732
              case pos =>
                have hir : i = (137731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137731
              case neg =>
                have hir : i = (137732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137732
        case neg =>
          by_cases h : i.val < 137736
          case pos =>
            by_cases h : i.val < 137734
            case pos =>
              have hir : i = (137733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137733
            case neg =>
              by_cases h : i.val < 137735
              case pos =>
                have hir : i = (137734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137734
              case neg =>
                have hir : i = (137735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137735
          case neg =>
            by_cases h : i.val < 137738
            case pos =>
              by_cases h : i.val < 137737
              case pos =>
                have hir : i = (137736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137736
              case neg =>
                have hir : i = (137737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137737
            case neg =>
              by_cases h : i.val < 137739
              case pos =>
                have hir : i = (137738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137738
              case neg =>
                have hir : i = (137739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I040

/-- The complete scalar relation interval [137740,137840). -/
theorem I041 (i : Fin 149155) (hlo : 137740 ≤ i.val) (hhi : i.val < 137840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 137790
  case pos =>
    by_cases h : i.val < 137765
    case pos =>
      by_cases h : i.val < 137752
      case pos =>
        by_cases h : i.val < 137746
        case pos =>
          by_cases h : i.val < 137743
          case pos =>
            by_cases h : i.val < 137741
            case pos =>
              have hir : i = (137740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137740
            case neg =>
              by_cases h : i.val < 137742
              case pos =>
                have hir : i = (137741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137741
              case neg =>
                have hir : i = (137742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137742
          case neg =>
            by_cases h : i.val < 137744
            case pos =>
              have hir : i = (137743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137743
            case neg =>
              by_cases h : i.val < 137745
              case pos =>
                have hir : i = (137744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137744
              case neg =>
                have hir : i = (137745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137745
        case neg =>
          by_cases h : i.val < 137749
          case pos =>
            by_cases h : i.val < 137747
            case pos =>
              have hir : i = (137746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137746
            case neg =>
              by_cases h : i.val < 137748
              case pos =>
                have hir : i = (137747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137747
              case neg =>
                have hir : i = (137748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137748
          case neg =>
            by_cases h : i.val < 137750
            case pos =>
              have hir : i = (137749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137749
            case neg =>
              by_cases h : i.val < 137751
              case pos =>
                have hir : i = (137750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137750
              case neg =>
                have hir : i = (137751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137751
      case neg =>
        by_cases h : i.val < 137758
        case pos =>
          by_cases h : i.val < 137755
          case pos =>
            by_cases h : i.val < 137753
            case pos =>
              have hir : i = (137752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137752
            case neg =>
              by_cases h : i.val < 137754
              case pos =>
                have hir : i = (137753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137753
              case neg =>
                have hir : i = (137754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137754
          case neg =>
            by_cases h : i.val < 137756
            case pos =>
              have hir : i = (137755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137755
            case neg =>
              by_cases h : i.val < 137757
              case pos =>
                have hir : i = (137756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137756
              case neg =>
                have hir : i = (137757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137757
        case neg =>
          by_cases h : i.val < 137761
          case pos =>
            by_cases h : i.val < 137759
            case pos =>
              have hir : i = (137758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137758
            case neg =>
              by_cases h : i.val < 137760
              case pos =>
                have hir : i = (137759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137759
              case neg =>
                have hir : i = (137760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137760
          case neg =>
            by_cases h : i.val < 137763
            case pos =>
              by_cases h : i.val < 137762
              case pos =>
                have hir : i = (137761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137761
              case neg =>
                have hir : i = (137762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137762
            case neg =>
              by_cases h : i.val < 137764
              case pos =>
                have hir : i = (137763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137763
              case neg =>
                have hir : i = (137764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137764
    case neg =>
      by_cases h : i.val < 137777
      case pos =>
        by_cases h : i.val < 137771
        case pos =>
          by_cases h : i.val < 137768
          case pos =>
            by_cases h : i.val < 137766
            case pos =>
              have hir : i = (137765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137765
            case neg =>
              by_cases h : i.val < 137767
              case pos =>
                have hir : i = (137766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137766
              case neg =>
                have hir : i = (137767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137767
          case neg =>
            by_cases h : i.val < 137769
            case pos =>
              have hir : i = (137768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137768
            case neg =>
              by_cases h : i.val < 137770
              case pos =>
                have hir : i = (137769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137769
              case neg =>
                have hir : i = (137770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137770
        case neg =>
          by_cases h : i.val < 137774
          case pos =>
            by_cases h : i.val < 137772
            case pos =>
              have hir : i = (137771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137771
            case neg =>
              by_cases h : i.val < 137773
              case pos =>
                have hir : i = (137772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137772
              case neg =>
                have hir : i = (137773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137773
          case neg =>
            by_cases h : i.val < 137775
            case pos =>
              have hir : i = (137774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137774
            case neg =>
              by_cases h : i.val < 137776
              case pos =>
                have hir : i = (137775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137775
              case neg =>
                have hir : i = (137776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137776
      case neg =>
        by_cases h : i.val < 137783
        case pos =>
          by_cases h : i.val < 137780
          case pos =>
            by_cases h : i.val < 137778
            case pos =>
              have hir : i = (137777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137777
            case neg =>
              by_cases h : i.val < 137779
              case pos =>
                have hir : i = (137778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137778
              case neg =>
                have hir : i = (137779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137779
          case neg =>
            by_cases h : i.val < 137781
            case pos =>
              have hir : i = (137780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137780
            case neg =>
              by_cases h : i.val < 137782
              case pos =>
                have hir : i = (137781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137781
              case neg =>
                have hir : i = (137782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137782
        case neg =>
          by_cases h : i.val < 137786
          case pos =>
            by_cases h : i.val < 137784
            case pos =>
              have hir : i = (137783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137783
            case neg =>
              by_cases h : i.val < 137785
              case pos =>
                have hir : i = (137784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137784
              case neg =>
                have hir : i = (137785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137785
          case neg =>
            by_cases h : i.val < 137788
            case pos =>
              by_cases h : i.val < 137787
              case pos =>
                have hir : i = (137786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137786
              case neg =>
                have hir : i = (137787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137787
            case neg =>
              by_cases h : i.val < 137789
              case pos =>
                have hir : i = (137788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137788
              case neg =>
                have hir : i = (137789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137789
  case neg =>
    by_cases h : i.val < 137815
    case pos =>
      by_cases h : i.val < 137802
      case pos =>
        by_cases h : i.val < 137796
        case pos =>
          by_cases h : i.val < 137793
          case pos =>
            by_cases h : i.val < 137791
            case pos =>
              have hir : i = (137790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137790
            case neg =>
              by_cases h : i.val < 137792
              case pos =>
                have hir : i = (137791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137791
              case neg =>
                have hir : i = (137792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137792
          case neg =>
            by_cases h : i.val < 137794
            case pos =>
              have hir : i = (137793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137793
            case neg =>
              by_cases h : i.val < 137795
              case pos =>
                have hir : i = (137794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137794
              case neg =>
                have hir : i = (137795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137795
        case neg =>
          by_cases h : i.val < 137799
          case pos =>
            by_cases h : i.val < 137797
            case pos =>
              have hir : i = (137796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137796
            case neg =>
              by_cases h : i.val < 137798
              case pos =>
                have hir : i = (137797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137797
              case neg =>
                have hir : i = (137798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137798
          case neg =>
            by_cases h : i.val < 137800
            case pos =>
              have hir : i = (137799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137799
            case neg =>
              by_cases h : i.val < 137801
              case pos =>
                have hir : i = (137800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137800
              case neg =>
                have hir : i = (137801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137801
      case neg =>
        by_cases h : i.val < 137808
        case pos =>
          by_cases h : i.val < 137805
          case pos =>
            by_cases h : i.val < 137803
            case pos =>
              have hir : i = (137802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137802
            case neg =>
              by_cases h : i.val < 137804
              case pos =>
                have hir : i = (137803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137803
              case neg =>
                have hir : i = (137804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137804
          case neg =>
            by_cases h : i.val < 137806
            case pos =>
              have hir : i = (137805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137805
            case neg =>
              by_cases h : i.val < 137807
              case pos =>
                have hir : i = (137806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137806
              case neg =>
                have hir : i = (137807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137807
        case neg =>
          by_cases h : i.val < 137811
          case pos =>
            by_cases h : i.val < 137809
            case pos =>
              have hir : i = (137808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137808
            case neg =>
              by_cases h : i.val < 137810
              case pos =>
                have hir : i = (137809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137809
              case neg =>
                have hir : i = (137810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137810
          case neg =>
            by_cases h : i.val < 137813
            case pos =>
              by_cases h : i.val < 137812
              case pos =>
                have hir : i = (137811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137811
              case neg =>
                have hir : i = (137812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137812
            case neg =>
              by_cases h : i.val < 137814
              case pos =>
                have hir : i = (137813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137813
              case neg =>
                have hir : i = (137814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137814
    case neg =>
      by_cases h : i.val < 137827
      case pos =>
        by_cases h : i.val < 137821
        case pos =>
          by_cases h : i.val < 137818
          case pos =>
            by_cases h : i.val < 137816
            case pos =>
              have hir : i = (137815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137815
            case neg =>
              by_cases h : i.val < 137817
              case pos =>
                have hir : i = (137816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137816
              case neg =>
                have hir : i = (137817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137817
          case neg =>
            by_cases h : i.val < 137819
            case pos =>
              have hir : i = (137818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137818
            case neg =>
              by_cases h : i.val < 137820
              case pos =>
                have hir : i = (137819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137819
              case neg =>
                have hir : i = (137820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137820
        case neg =>
          by_cases h : i.val < 137824
          case pos =>
            by_cases h : i.val < 137822
            case pos =>
              have hir : i = (137821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137821
            case neg =>
              by_cases h : i.val < 137823
              case pos =>
                have hir : i = (137822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137822
              case neg =>
                have hir : i = (137823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137823
          case neg =>
            by_cases h : i.val < 137825
            case pos =>
              have hir : i = (137824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137824
            case neg =>
              by_cases h : i.val < 137826
              case pos =>
                have hir : i = (137825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137825
              case neg =>
                have hir : i = (137826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137826
      case neg =>
        by_cases h : i.val < 137833
        case pos =>
          by_cases h : i.val < 137830
          case pos =>
            by_cases h : i.val < 137828
            case pos =>
              have hir : i = (137827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137827
            case neg =>
              by_cases h : i.val < 137829
              case pos =>
                have hir : i = (137828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137828
              case neg =>
                have hir : i = (137829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137829
          case neg =>
            by_cases h : i.val < 137831
            case pos =>
              have hir : i = (137830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137830
            case neg =>
              by_cases h : i.val < 137832
              case pos =>
                have hir : i = (137831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137831
              case neg =>
                have hir : i = (137832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137832
        case neg =>
          by_cases h : i.val < 137836
          case pos =>
            by_cases h : i.val < 137834
            case pos =>
              have hir : i = (137833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137833
            case neg =>
              by_cases h : i.val < 137835
              case pos =>
                have hir : i = (137834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137834
              case neg =>
                have hir : i = (137835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137835
          case neg =>
            by_cases h : i.val < 137838
            case pos =>
              by_cases h : i.val < 137837
              case pos =>
                have hir : i = (137836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137836
              case neg =>
                have hir : i = (137837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137837
            case neg =>
              by_cases h : i.val < 137839
              case pos =>
                have hir : i = (137838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137838
              case neg =>
                have hir : i = (137839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I041

/-- The complete scalar relation interval [137840,137940). -/
theorem I042 (i : Fin 149155) (hlo : 137840 ≤ i.val) (hhi : i.val < 137940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 137890
  case pos =>
    by_cases h : i.val < 137865
    case pos =>
      by_cases h : i.val < 137852
      case pos =>
        by_cases h : i.val < 137846
        case pos =>
          by_cases h : i.val < 137843
          case pos =>
            by_cases h : i.val < 137841
            case pos =>
              have hir : i = (137840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137840
            case neg =>
              by_cases h : i.val < 137842
              case pos =>
                have hir : i = (137841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137841
              case neg =>
                have hir : i = (137842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137842
          case neg =>
            by_cases h : i.val < 137844
            case pos =>
              have hir : i = (137843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137843
            case neg =>
              by_cases h : i.val < 137845
              case pos =>
                have hir : i = (137844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137844
              case neg =>
                have hir : i = (137845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137845
        case neg =>
          by_cases h : i.val < 137849
          case pos =>
            by_cases h : i.val < 137847
            case pos =>
              have hir : i = (137846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137846
            case neg =>
              by_cases h : i.val < 137848
              case pos =>
                have hir : i = (137847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137847
              case neg =>
                have hir : i = (137848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137848
          case neg =>
            by_cases h : i.val < 137850
            case pos =>
              have hir : i = (137849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137849
            case neg =>
              by_cases h : i.val < 137851
              case pos =>
                have hir : i = (137850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137850
              case neg =>
                have hir : i = (137851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137851
      case neg =>
        by_cases h : i.val < 137858
        case pos =>
          by_cases h : i.val < 137855
          case pos =>
            by_cases h : i.val < 137853
            case pos =>
              have hir : i = (137852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137852
            case neg =>
              by_cases h : i.val < 137854
              case pos =>
                have hir : i = (137853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137853
              case neg =>
                have hir : i = (137854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137854
          case neg =>
            by_cases h : i.val < 137856
            case pos =>
              have hir : i = (137855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137855
            case neg =>
              by_cases h : i.val < 137857
              case pos =>
                have hir : i = (137856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137856
              case neg =>
                have hir : i = (137857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137857
        case neg =>
          by_cases h : i.val < 137861
          case pos =>
            by_cases h : i.val < 137859
            case pos =>
              have hir : i = (137858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137858
            case neg =>
              by_cases h : i.val < 137860
              case pos =>
                have hir : i = (137859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137859
              case neg =>
                have hir : i = (137860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137860
          case neg =>
            by_cases h : i.val < 137863
            case pos =>
              by_cases h : i.val < 137862
              case pos =>
                have hir : i = (137861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137861
              case neg =>
                have hir : i = (137862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137862
            case neg =>
              by_cases h : i.val < 137864
              case pos =>
                have hir : i = (137863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137863
              case neg =>
                have hir : i = (137864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137864
    case neg =>
      by_cases h : i.val < 137877
      case pos =>
        by_cases h : i.val < 137871
        case pos =>
          by_cases h : i.val < 137868
          case pos =>
            by_cases h : i.val < 137866
            case pos =>
              have hir : i = (137865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137865
            case neg =>
              by_cases h : i.val < 137867
              case pos =>
                have hir : i = (137866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137866
              case neg =>
                have hir : i = (137867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137867
          case neg =>
            by_cases h : i.val < 137869
            case pos =>
              have hir : i = (137868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137868
            case neg =>
              by_cases h : i.val < 137870
              case pos =>
                have hir : i = (137869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137869
              case neg =>
                have hir : i = (137870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137870
        case neg =>
          by_cases h : i.val < 137874
          case pos =>
            by_cases h : i.val < 137872
            case pos =>
              have hir : i = (137871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137871
            case neg =>
              by_cases h : i.val < 137873
              case pos =>
                have hir : i = (137872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137872
              case neg =>
                have hir : i = (137873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137873
          case neg =>
            by_cases h : i.val < 137875
            case pos =>
              have hir : i = (137874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137874
            case neg =>
              by_cases h : i.val < 137876
              case pos =>
                have hir : i = (137875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137875
              case neg =>
                have hir : i = (137876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137876
      case neg =>
        by_cases h : i.val < 137883
        case pos =>
          by_cases h : i.val < 137880
          case pos =>
            by_cases h : i.val < 137878
            case pos =>
              have hir : i = (137877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137877
            case neg =>
              by_cases h : i.val < 137879
              case pos =>
                have hir : i = (137878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137878
              case neg =>
                have hir : i = (137879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137879
          case neg =>
            by_cases h : i.val < 137881
            case pos =>
              have hir : i = (137880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137880
            case neg =>
              by_cases h : i.val < 137882
              case pos =>
                have hir : i = (137881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137881
              case neg =>
                have hir : i = (137882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137882
        case neg =>
          by_cases h : i.val < 137886
          case pos =>
            by_cases h : i.val < 137884
            case pos =>
              have hir : i = (137883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137883
            case neg =>
              by_cases h : i.val < 137885
              case pos =>
                have hir : i = (137884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137884
              case neg =>
                have hir : i = (137885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137885
          case neg =>
            by_cases h : i.val < 137888
            case pos =>
              by_cases h : i.val < 137887
              case pos =>
                have hir : i = (137886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137886
              case neg =>
                have hir : i = (137887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137887
            case neg =>
              by_cases h : i.val < 137889
              case pos =>
                have hir : i = (137888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137888
              case neg =>
                have hir : i = (137889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137889
  case neg =>
    by_cases h : i.val < 137915
    case pos =>
      by_cases h : i.val < 137902
      case pos =>
        by_cases h : i.val < 137896
        case pos =>
          by_cases h : i.val < 137893
          case pos =>
            by_cases h : i.val < 137891
            case pos =>
              have hir : i = (137890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137890
            case neg =>
              by_cases h : i.val < 137892
              case pos =>
                have hir : i = (137891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137891
              case neg =>
                have hir : i = (137892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137892
          case neg =>
            by_cases h : i.val < 137894
            case pos =>
              have hir : i = (137893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137893
            case neg =>
              by_cases h : i.val < 137895
              case pos =>
                have hir : i = (137894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137894
              case neg =>
                have hir : i = (137895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137895
        case neg =>
          by_cases h : i.val < 137899
          case pos =>
            by_cases h : i.val < 137897
            case pos =>
              have hir : i = (137896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137896
            case neg =>
              by_cases h : i.val < 137898
              case pos =>
                have hir : i = (137897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137897
              case neg =>
                have hir : i = (137898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137898
          case neg =>
            by_cases h : i.val < 137900
            case pos =>
              have hir : i = (137899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137899
            case neg =>
              by_cases h : i.val < 137901
              case pos =>
                have hir : i = (137900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137900
              case neg =>
                have hir : i = (137901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137901
      case neg =>
        by_cases h : i.val < 137908
        case pos =>
          by_cases h : i.val < 137905
          case pos =>
            by_cases h : i.val < 137903
            case pos =>
              have hir : i = (137902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137902
            case neg =>
              by_cases h : i.val < 137904
              case pos =>
                have hir : i = (137903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137903
              case neg =>
                have hir : i = (137904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137904
          case neg =>
            by_cases h : i.val < 137906
            case pos =>
              have hir : i = (137905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137905
            case neg =>
              by_cases h : i.val < 137907
              case pos =>
                have hir : i = (137906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137906
              case neg =>
                have hir : i = (137907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137907
        case neg =>
          by_cases h : i.val < 137911
          case pos =>
            by_cases h : i.val < 137909
            case pos =>
              have hir : i = (137908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137908
            case neg =>
              by_cases h : i.val < 137910
              case pos =>
                have hir : i = (137909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137909
              case neg =>
                have hir : i = (137910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137910
          case neg =>
            by_cases h : i.val < 137913
            case pos =>
              by_cases h : i.val < 137912
              case pos =>
                have hir : i = (137911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137911
              case neg =>
                have hir : i = (137912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137912
            case neg =>
              by_cases h : i.val < 137914
              case pos =>
                have hir : i = (137913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137913
              case neg =>
                have hir : i = (137914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137914
    case neg =>
      by_cases h : i.val < 137927
      case pos =>
        by_cases h : i.val < 137921
        case pos =>
          by_cases h : i.val < 137918
          case pos =>
            by_cases h : i.val < 137916
            case pos =>
              have hir : i = (137915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137915
            case neg =>
              by_cases h : i.val < 137917
              case pos =>
                have hir : i = (137916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137916
              case neg =>
                have hir : i = (137917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137917
          case neg =>
            by_cases h : i.val < 137919
            case pos =>
              have hir : i = (137918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137918
            case neg =>
              by_cases h : i.val < 137920
              case pos =>
                have hir : i = (137919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137919
              case neg =>
                have hir : i = (137920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137920
        case neg =>
          by_cases h : i.val < 137924
          case pos =>
            by_cases h : i.val < 137922
            case pos =>
              have hir : i = (137921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137921
            case neg =>
              by_cases h : i.val < 137923
              case pos =>
                have hir : i = (137922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137922
              case neg =>
                have hir : i = (137923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137923
          case neg =>
            by_cases h : i.val < 137925
            case pos =>
              have hir : i = (137924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137924
            case neg =>
              by_cases h : i.val < 137926
              case pos =>
                have hir : i = (137925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137925
              case neg =>
                have hir : i = (137926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137926
      case neg =>
        by_cases h : i.val < 137933
        case pos =>
          by_cases h : i.val < 137930
          case pos =>
            by_cases h : i.val < 137928
            case pos =>
              have hir : i = (137927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137927
            case neg =>
              by_cases h : i.val < 137929
              case pos =>
                have hir : i = (137928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137928
              case neg =>
                have hir : i = (137929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137929
          case neg =>
            by_cases h : i.val < 137931
            case pos =>
              have hir : i = (137930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137930
            case neg =>
              by_cases h : i.val < 137932
              case pos =>
                have hir : i = (137931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137931
              case neg =>
                have hir : i = (137932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137932
        case neg =>
          by_cases h : i.val < 137936
          case pos =>
            by_cases h : i.val < 137934
            case pos =>
              have hir : i = (137933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137933
            case neg =>
              by_cases h : i.val < 137935
              case pos =>
                have hir : i = (137934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137934
              case neg =>
                have hir : i = (137935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137935
          case neg =>
            by_cases h : i.val < 137938
            case pos =>
              by_cases h : i.val < 137937
              case pos =>
                have hir : i = (137936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137936
              case neg =>
                have hir : i = (137937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137937
            case neg =>
              by_cases h : i.val < 137939
              case pos =>
                have hir : i = (137938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137938
              case neg =>
                have hir : i = (137939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I042

/-- The complete scalar relation interval [137940,138040). -/
theorem I043 (i : Fin 149155) (hlo : 137940 ≤ i.val) (hhi : i.val < 138040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 137990
  case pos =>
    by_cases h : i.val < 137965
    case pos =>
      by_cases h : i.val < 137952
      case pos =>
        by_cases h : i.val < 137946
        case pos =>
          by_cases h : i.val < 137943
          case pos =>
            by_cases h : i.val < 137941
            case pos =>
              have hir : i = (137940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137940
            case neg =>
              by_cases h : i.val < 137942
              case pos =>
                have hir : i = (137941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137941
              case neg =>
                have hir : i = (137942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137942
          case neg =>
            by_cases h : i.val < 137944
            case pos =>
              have hir : i = (137943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137943
            case neg =>
              by_cases h : i.val < 137945
              case pos =>
                have hir : i = (137944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137944
              case neg =>
                have hir : i = (137945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137945
        case neg =>
          by_cases h : i.val < 137949
          case pos =>
            by_cases h : i.val < 137947
            case pos =>
              have hir : i = (137946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137946
            case neg =>
              by_cases h : i.val < 137948
              case pos =>
                have hir : i = (137947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137947
              case neg =>
                have hir : i = (137948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137948
          case neg =>
            by_cases h : i.val < 137950
            case pos =>
              have hir : i = (137949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137949
            case neg =>
              by_cases h : i.val < 137951
              case pos =>
                have hir : i = (137950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137950
              case neg =>
                have hir : i = (137951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137951
      case neg =>
        by_cases h : i.val < 137958
        case pos =>
          by_cases h : i.val < 137955
          case pos =>
            by_cases h : i.val < 137953
            case pos =>
              have hir : i = (137952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137952
            case neg =>
              by_cases h : i.val < 137954
              case pos =>
                have hir : i = (137953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137953
              case neg =>
                have hir : i = (137954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137954
          case neg =>
            by_cases h : i.val < 137956
            case pos =>
              have hir : i = (137955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137955
            case neg =>
              by_cases h : i.val < 137957
              case pos =>
                have hir : i = (137956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137956
              case neg =>
                have hir : i = (137957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137957
        case neg =>
          by_cases h : i.val < 137961
          case pos =>
            by_cases h : i.val < 137959
            case pos =>
              have hir : i = (137958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137958
            case neg =>
              by_cases h : i.val < 137960
              case pos =>
                have hir : i = (137959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137959
              case neg =>
                have hir : i = (137960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137960
          case neg =>
            by_cases h : i.val < 137963
            case pos =>
              by_cases h : i.val < 137962
              case pos =>
                have hir : i = (137961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137961
              case neg =>
                have hir : i = (137962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137962
            case neg =>
              by_cases h : i.val < 137964
              case pos =>
                have hir : i = (137963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137963
              case neg =>
                have hir : i = (137964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137964
    case neg =>
      by_cases h : i.val < 137977
      case pos =>
        by_cases h : i.val < 137971
        case pos =>
          by_cases h : i.val < 137968
          case pos =>
            by_cases h : i.val < 137966
            case pos =>
              have hir : i = (137965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137965
            case neg =>
              by_cases h : i.val < 137967
              case pos =>
                have hir : i = (137966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137966
              case neg =>
                have hir : i = (137967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137967
          case neg =>
            by_cases h : i.val < 137969
            case pos =>
              have hir : i = (137968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137968
            case neg =>
              by_cases h : i.val < 137970
              case pos =>
                have hir : i = (137969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137969
              case neg =>
                have hir : i = (137970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137970
        case neg =>
          by_cases h : i.val < 137974
          case pos =>
            by_cases h : i.val < 137972
            case pos =>
              have hir : i = (137971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137971
            case neg =>
              by_cases h : i.val < 137973
              case pos =>
                have hir : i = (137972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137972
              case neg =>
                have hir : i = (137973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137973
          case neg =>
            by_cases h : i.val < 137975
            case pos =>
              have hir : i = (137974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137974
            case neg =>
              by_cases h : i.val < 137976
              case pos =>
                have hir : i = (137975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137975
              case neg =>
                have hir : i = (137976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137976
      case neg =>
        by_cases h : i.val < 137983
        case pos =>
          by_cases h : i.val < 137980
          case pos =>
            by_cases h : i.val < 137978
            case pos =>
              have hir : i = (137977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137977
            case neg =>
              by_cases h : i.val < 137979
              case pos =>
                have hir : i = (137978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137978
              case neg =>
                have hir : i = (137979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137979
          case neg =>
            by_cases h : i.val < 137981
            case pos =>
              have hir : i = (137980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137980
            case neg =>
              by_cases h : i.val < 137982
              case pos =>
                have hir : i = (137981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137981
              case neg =>
                have hir : i = (137982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137982
        case neg =>
          by_cases h : i.val < 137986
          case pos =>
            by_cases h : i.val < 137984
            case pos =>
              have hir : i = (137983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137983
            case neg =>
              by_cases h : i.val < 137985
              case pos =>
                have hir : i = (137984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137984
              case neg =>
                have hir : i = (137985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137985
          case neg =>
            by_cases h : i.val < 137988
            case pos =>
              by_cases h : i.val < 137987
              case pos =>
                have hir : i = (137986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137986
              case neg =>
                have hir : i = (137987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137987
            case neg =>
              by_cases h : i.val < 137989
              case pos =>
                have hir : i = (137988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137988
              case neg =>
                have hir : i = (137989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137989
  case neg =>
    by_cases h : i.val < 138015
    case pos =>
      by_cases h : i.val < 138002
      case pos =>
        by_cases h : i.val < 137996
        case pos =>
          by_cases h : i.val < 137993
          case pos =>
            by_cases h : i.val < 137991
            case pos =>
              have hir : i = (137990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137990
            case neg =>
              by_cases h : i.val < 137992
              case pos =>
                have hir : i = (137991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137991
              case neg =>
                have hir : i = (137992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137992
          case neg =>
            by_cases h : i.val < 137994
            case pos =>
              have hir : i = (137993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137993
            case neg =>
              by_cases h : i.val < 137995
              case pos =>
                have hir : i = (137994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137994
              case neg =>
                have hir : i = (137995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137995
        case neg =>
          by_cases h : i.val < 137999
          case pos =>
            by_cases h : i.val < 137997
            case pos =>
              have hir : i = (137996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137996
            case neg =>
              by_cases h : i.val < 137998
              case pos =>
                have hir : i = (137997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137997
              case neg =>
                have hir : i = (137998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_137998
          case neg =>
            by_cases h : i.val < 138000
            case pos =>
              have hir : i = (137999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_137999
            case neg =>
              by_cases h : i.val < 138001
              case pos =>
                have hir : i = (138000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138000
              case neg =>
                have hir : i = (138001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138001
      case neg =>
        by_cases h : i.val < 138008
        case pos =>
          by_cases h : i.val < 138005
          case pos =>
            by_cases h : i.val < 138003
            case pos =>
              have hir : i = (138002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138002
            case neg =>
              by_cases h : i.val < 138004
              case pos =>
                have hir : i = (138003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138003
              case neg =>
                have hir : i = (138004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138004
          case neg =>
            by_cases h : i.val < 138006
            case pos =>
              have hir : i = (138005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138005
            case neg =>
              by_cases h : i.val < 138007
              case pos =>
                have hir : i = (138006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138006
              case neg =>
                have hir : i = (138007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138007
        case neg =>
          by_cases h : i.val < 138011
          case pos =>
            by_cases h : i.val < 138009
            case pos =>
              have hir : i = (138008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138008
            case neg =>
              by_cases h : i.val < 138010
              case pos =>
                have hir : i = (138009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138009
              case neg =>
                have hir : i = (138010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138010
          case neg =>
            by_cases h : i.val < 138013
            case pos =>
              by_cases h : i.val < 138012
              case pos =>
                have hir : i = (138011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138011
              case neg =>
                have hir : i = (138012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138012
            case neg =>
              by_cases h : i.val < 138014
              case pos =>
                have hir : i = (138013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138013
              case neg =>
                have hir : i = (138014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138014
    case neg =>
      by_cases h : i.val < 138027
      case pos =>
        by_cases h : i.val < 138021
        case pos =>
          by_cases h : i.val < 138018
          case pos =>
            by_cases h : i.val < 138016
            case pos =>
              have hir : i = (138015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138015
            case neg =>
              by_cases h : i.val < 138017
              case pos =>
                have hir : i = (138016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138016
              case neg =>
                have hir : i = (138017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138017
          case neg =>
            by_cases h : i.val < 138019
            case pos =>
              have hir : i = (138018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138018
            case neg =>
              by_cases h : i.val < 138020
              case pos =>
                have hir : i = (138019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138019
              case neg =>
                have hir : i = (138020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138020
        case neg =>
          by_cases h : i.val < 138024
          case pos =>
            by_cases h : i.val < 138022
            case pos =>
              have hir : i = (138021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138021
            case neg =>
              by_cases h : i.val < 138023
              case pos =>
                have hir : i = (138022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138022
              case neg =>
                have hir : i = (138023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138023
          case neg =>
            by_cases h : i.val < 138025
            case pos =>
              have hir : i = (138024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138024
            case neg =>
              by_cases h : i.val < 138026
              case pos =>
                have hir : i = (138025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138025
              case neg =>
                have hir : i = (138026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138026
      case neg =>
        by_cases h : i.val < 138033
        case pos =>
          by_cases h : i.val < 138030
          case pos =>
            by_cases h : i.val < 138028
            case pos =>
              have hir : i = (138027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138027
            case neg =>
              by_cases h : i.val < 138029
              case pos =>
                have hir : i = (138028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138028
              case neg =>
                have hir : i = (138029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138029
          case neg =>
            by_cases h : i.val < 138031
            case pos =>
              have hir : i = (138030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138030
            case neg =>
              by_cases h : i.val < 138032
              case pos =>
                have hir : i = (138031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138031
              case neg =>
                have hir : i = (138032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138032
        case neg =>
          by_cases h : i.val < 138036
          case pos =>
            by_cases h : i.val < 138034
            case pos =>
              have hir : i = (138033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138033
            case neg =>
              by_cases h : i.val < 138035
              case pos =>
                have hir : i = (138034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138034
              case neg =>
                have hir : i = (138035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138035
          case neg =>
            by_cases h : i.val < 138038
            case pos =>
              by_cases h : i.val < 138037
              case pos =>
                have hir : i = (138036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138036
              case neg =>
                have hir : i = (138037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138037
            case neg =>
              by_cases h : i.val < 138039
              case pos =>
                have hir : i = (138038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138038
              case neg =>
                have hir : i = (138039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I043

/-- The complete scalar relation interval [138040,138140). -/
theorem I044 (i : Fin 149155) (hlo : 138040 ≤ i.val) (hhi : i.val < 138140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 138090
  case pos =>
    by_cases h : i.val < 138065
    case pos =>
      by_cases h : i.val < 138052
      case pos =>
        by_cases h : i.val < 138046
        case pos =>
          by_cases h : i.val < 138043
          case pos =>
            by_cases h : i.val < 138041
            case pos =>
              have hir : i = (138040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138040
            case neg =>
              by_cases h : i.val < 138042
              case pos =>
                have hir : i = (138041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138041
              case neg =>
                have hir : i = (138042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138042
          case neg =>
            by_cases h : i.val < 138044
            case pos =>
              have hir : i = (138043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138043
            case neg =>
              by_cases h : i.val < 138045
              case pos =>
                have hir : i = (138044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138044
              case neg =>
                have hir : i = (138045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138045
        case neg =>
          by_cases h : i.val < 138049
          case pos =>
            by_cases h : i.val < 138047
            case pos =>
              have hir : i = (138046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138046
            case neg =>
              by_cases h : i.val < 138048
              case pos =>
                have hir : i = (138047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138047
              case neg =>
                have hir : i = (138048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138048
          case neg =>
            by_cases h : i.val < 138050
            case pos =>
              have hir : i = (138049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138049
            case neg =>
              by_cases h : i.val < 138051
              case pos =>
                have hir : i = (138050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138050
              case neg =>
                have hir : i = (138051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138051
      case neg =>
        by_cases h : i.val < 138058
        case pos =>
          by_cases h : i.val < 138055
          case pos =>
            by_cases h : i.val < 138053
            case pos =>
              have hir : i = (138052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138052
            case neg =>
              by_cases h : i.val < 138054
              case pos =>
                have hir : i = (138053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138053
              case neg =>
                have hir : i = (138054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138054
          case neg =>
            by_cases h : i.val < 138056
            case pos =>
              have hir : i = (138055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138055
            case neg =>
              by_cases h : i.val < 138057
              case pos =>
                have hir : i = (138056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138056
              case neg =>
                have hir : i = (138057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138057
        case neg =>
          by_cases h : i.val < 138061
          case pos =>
            by_cases h : i.val < 138059
            case pos =>
              have hir : i = (138058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138058
            case neg =>
              by_cases h : i.val < 138060
              case pos =>
                have hir : i = (138059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138059
              case neg =>
                have hir : i = (138060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138060
          case neg =>
            by_cases h : i.val < 138063
            case pos =>
              by_cases h : i.val < 138062
              case pos =>
                have hir : i = (138061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138061
              case neg =>
                have hir : i = (138062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138062
            case neg =>
              by_cases h : i.val < 138064
              case pos =>
                have hir : i = (138063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138063
              case neg =>
                have hir : i = (138064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138064
    case neg =>
      by_cases h : i.val < 138077
      case pos =>
        by_cases h : i.val < 138071
        case pos =>
          by_cases h : i.val < 138068
          case pos =>
            by_cases h : i.val < 138066
            case pos =>
              have hir : i = (138065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138065
            case neg =>
              by_cases h : i.val < 138067
              case pos =>
                have hir : i = (138066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138066
              case neg =>
                have hir : i = (138067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138067
          case neg =>
            by_cases h : i.val < 138069
            case pos =>
              have hir : i = (138068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138068
            case neg =>
              by_cases h : i.val < 138070
              case pos =>
                have hir : i = (138069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138069
              case neg =>
                have hir : i = (138070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138070
        case neg =>
          by_cases h : i.val < 138074
          case pos =>
            by_cases h : i.val < 138072
            case pos =>
              have hir : i = (138071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138071
            case neg =>
              by_cases h : i.val < 138073
              case pos =>
                have hir : i = (138072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138072
              case neg =>
                have hir : i = (138073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138073
          case neg =>
            by_cases h : i.val < 138075
            case pos =>
              have hir : i = (138074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138074
            case neg =>
              by_cases h : i.val < 138076
              case pos =>
                have hir : i = (138075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138075
              case neg =>
                have hir : i = (138076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138076
      case neg =>
        by_cases h : i.val < 138083
        case pos =>
          by_cases h : i.val < 138080
          case pos =>
            by_cases h : i.val < 138078
            case pos =>
              have hir : i = (138077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138077
            case neg =>
              by_cases h : i.val < 138079
              case pos =>
                have hir : i = (138078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138078
              case neg =>
                have hir : i = (138079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138079
          case neg =>
            by_cases h : i.val < 138081
            case pos =>
              have hir : i = (138080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138080
            case neg =>
              by_cases h : i.val < 138082
              case pos =>
                have hir : i = (138081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138081
              case neg =>
                have hir : i = (138082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138082
        case neg =>
          by_cases h : i.val < 138086
          case pos =>
            by_cases h : i.val < 138084
            case pos =>
              have hir : i = (138083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138083
            case neg =>
              by_cases h : i.val < 138085
              case pos =>
                have hir : i = (138084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138084
              case neg =>
                have hir : i = (138085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138085
          case neg =>
            by_cases h : i.val < 138088
            case pos =>
              by_cases h : i.val < 138087
              case pos =>
                have hir : i = (138086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138086
              case neg =>
                have hir : i = (138087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138087
            case neg =>
              by_cases h : i.val < 138089
              case pos =>
                have hir : i = (138088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138088
              case neg =>
                have hir : i = (138089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138089
  case neg =>
    by_cases h : i.val < 138115
    case pos =>
      by_cases h : i.val < 138102
      case pos =>
        by_cases h : i.val < 138096
        case pos =>
          by_cases h : i.val < 138093
          case pos =>
            by_cases h : i.val < 138091
            case pos =>
              have hir : i = (138090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138090
            case neg =>
              by_cases h : i.val < 138092
              case pos =>
                have hir : i = (138091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138091
              case neg =>
                have hir : i = (138092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138092
          case neg =>
            by_cases h : i.val < 138094
            case pos =>
              have hir : i = (138093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138093
            case neg =>
              by_cases h : i.val < 138095
              case pos =>
                have hir : i = (138094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138094
              case neg =>
                have hir : i = (138095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138095
        case neg =>
          by_cases h : i.val < 138099
          case pos =>
            by_cases h : i.val < 138097
            case pos =>
              have hir : i = (138096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138096
            case neg =>
              by_cases h : i.val < 138098
              case pos =>
                have hir : i = (138097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138097
              case neg =>
                have hir : i = (138098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138098
          case neg =>
            by_cases h : i.val < 138100
            case pos =>
              have hir : i = (138099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138099
            case neg =>
              by_cases h : i.val < 138101
              case pos =>
                have hir : i = (138100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138100
              case neg =>
                have hir : i = (138101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138101
      case neg =>
        by_cases h : i.val < 138108
        case pos =>
          by_cases h : i.val < 138105
          case pos =>
            by_cases h : i.val < 138103
            case pos =>
              have hir : i = (138102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138102
            case neg =>
              by_cases h : i.val < 138104
              case pos =>
                have hir : i = (138103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138103
              case neg =>
                have hir : i = (138104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138104
          case neg =>
            by_cases h : i.val < 138106
            case pos =>
              have hir : i = (138105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138105
            case neg =>
              by_cases h : i.val < 138107
              case pos =>
                have hir : i = (138106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138106
              case neg =>
                have hir : i = (138107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138107
        case neg =>
          by_cases h : i.val < 138111
          case pos =>
            by_cases h : i.val < 138109
            case pos =>
              have hir : i = (138108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138108
            case neg =>
              by_cases h : i.val < 138110
              case pos =>
                have hir : i = (138109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138109
              case neg =>
                have hir : i = (138110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138110
          case neg =>
            by_cases h : i.val < 138113
            case pos =>
              by_cases h : i.val < 138112
              case pos =>
                have hir : i = (138111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138111
              case neg =>
                have hir : i = (138112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138112
            case neg =>
              by_cases h : i.val < 138114
              case pos =>
                have hir : i = (138113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138113
              case neg =>
                have hir : i = (138114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138114
    case neg =>
      by_cases h : i.val < 138127
      case pos =>
        by_cases h : i.val < 138121
        case pos =>
          by_cases h : i.val < 138118
          case pos =>
            by_cases h : i.val < 138116
            case pos =>
              have hir : i = (138115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138115
            case neg =>
              by_cases h : i.val < 138117
              case pos =>
                have hir : i = (138116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138116
              case neg =>
                have hir : i = (138117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138117
          case neg =>
            by_cases h : i.val < 138119
            case pos =>
              have hir : i = (138118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138118
            case neg =>
              by_cases h : i.val < 138120
              case pos =>
                have hir : i = (138119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138119
              case neg =>
                have hir : i = (138120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138120
        case neg =>
          by_cases h : i.val < 138124
          case pos =>
            by_cases h : i.val < 138122
            case pos =>
              have hir : i = (138121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138121
            case neg =>
              by_cases h : i.val < 138123
              case pos =>
                have hir : i = (138122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138122
              case neg =>
                have hir : i = (138123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138123
          case neg =>
            by_cases h : i.val < 138125
            case pos =>
              have hir : i = (138124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138124
            case neg =>
              by_cases h : i.val < 138126
              case pos =>
                have hir : i = (138125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138125
              case neg =>
                have hir : i = (138126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138126
      case neg =>
        by_cases h : i.val < 138133
        case pos =>
          by_cases h : i.val < 138130
          case pos =>
            by_cases h : i.val < 138128
            case pos =>
              have hir : i = (138127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138127
            case neg =>
              by_cases h : i.val < 138129
              case pos =>
                have hir : i = (138128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138128
              case neg =>
                have hir : i = (138129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138129
          case neg =>
            by_cases h : i.val < 138131
            case pos =>
              have hir : i = (138130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138130
            case neg =>
              by_cases h : i.val < 138132
              case pos =>
                have hir : i = (138131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138131
              case neg =>
                have hir : i = (138132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138132
        case neg =>
          by_cases h : i.val < 138136
          case pos =>
            by_cases h : i.val < 138134
            case pos =>
              have hir : i = (138133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138133
            case neg =>
              by_cases h : i.val < 138135
              case pos =>
                have hir : i = (138134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138134
              case neg =>
                have hir : i = (138135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138135
          case neg =>
            by_cases h : i.val < 138138
            case pos =>
              by_cases h : i.val < 138137
              case pos =>
                have hir : i = (138136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138136
              case neg =>
                have hir : i = (138137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138137
            case neg =>
              by_cases h : i.val < 138139
              case pos =>
                have hir : i = (138138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138138
              case neg =>
                have hir : i = (138139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I044

/-- The complete scalar relation interval [138140,138240). -/
theorem I045 (i : Fin 149155) (hlo : 138140 ≤ i.val) (hhi : i.val < 138240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 138190
  case pos =>
    by_cases h : i.val < 138165
    case pos =>
      by_cases h : i.val < 138152
      case pos =>
        by_cases h : i.val < 138146
        case pos =>
          by_cases h : i.val < 138143
          case pos =>
            by_cases h : i.val < 138141
            case pos =>
              have hir : i = (138140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138140
            case neg =>
              by_cases h : i.val < 138142
              case pos =>
                have hir : i = (138141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138141
              case neg =>
                have hir : i = (138142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138142
          case neg =>
            by_cases h : i.val < 138144
            case pos =>
              have hir : i = (138143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138143
            case neg =>
              by_cases h : i.val < 138145
              case pos =>
                have hir : i = (138144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138144
              case neg =>
                have hir : i = (138145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138145
        case neg =>
          by_cases h : i.val < 138149
          case pos =>
            by_cases h : i.val < 138147
            case pos =>
              have hir : i = (138146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138146
            case neg =>
              by_cases h : i.val < 138148
              case pos =>
                have hir : i = (138147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138147
              case neg =>
                have hir : i = (138148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138148
          case neg =>
            by_cases h : i.val < 138150
            case pos =>
              have hir : i = (138149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138149
            case neg =>
              by_cases h : i.val < 138151
              case pos =>
                have hir : i = (138150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138150
              case neg =>
                have hir : i = (138151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138151
      case neg =>
        by_cases h : i.val < 138158
        case pos =>
          by_cases h : i.val < 138155
          case pos =>
            by_cases h : i.val < 138153
            case pos =>
              have hir : i = (138152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138152
            case neg =>
              by_cases h : i.val < 138154
              case pos =>
                have hir : i = (138153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138153
              case neg =>
                have hir : i = (138154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138154
          case neg =>
            by_cases h : i.val < 138156
            case pos =>
              have hir : i = (138155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138155
            case neg =>
              by_cases h : i.val < 138157
              case pos =>
                have hir : i = (138156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138156
              case neg =>
                have hir : i = (138157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138157
        case neg =>
          by_cases h : i.val < 138161
          case pos =>
            by_cases h : i.val < 138159
            case pos =>
              have hir : i = (138158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138158
            case neg =>
              by_cases h : i.val < 138160
              case pos =>
                have hir : i = (138159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138159
              case neg =>
                have hir : i = (138160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138160
          case neg =>
            by_cases h : i.val < 138163
            case pos =>
              by_cases h : i.val < 138162
              case pos =>
                have hir : i = (138161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138161
              case neg =>
                have hir : i = (138162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138162
            case neg =>
              by_cases h : i.val < 138164
              case pos =>
                have hir : i = (138163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138163
              case neg =>
                have hir : i = (138164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138164
    case neg =>
      by_cases h : i.val < 138177
      case pos =>
        by_cases h : i.val < 138171
        case pos =>
          by_cases h : i.val < 138168
          case pos =>
            by_cases h : i.val < 138166
            case pos =>
              have hir : i = (138165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138165
            case neg =>
              by_cases h : i.val < 138167
              case pos =>
                have hir : i = (138166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138166
              case neg =>
                have hir : i = (138167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138167
          case neg =>
            by_cases h : i.val < 138169
            case pos =>
              have hir : i = (138168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138168
            case neg =>
              by_cases h : i.val < 138170
              case pos =>
                have hir : i = (138169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138169
              case neg =>
                have hir : i = (138170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138170
        case neg =>
          by_cases h : i.val < 138174
          case pos =>
            by_cases h : i.val < 138172
            case pos =>
              have hir : i = (138171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138171
            case neg =>
              by_cases h : i.val < 138173
              case pos =>
                have hir : i = (138172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138172
              case neg =>
                have hir : i = (138173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138173
          case neg =>
            by_cases h : i.val < 138175
            case pos =>
              have hir : i = (138174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138174
            case neg =>
              by_cases h : i.val < 138176
              case pos =>
                have hir : i = (138175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138175
              case neg =>
                have hir : i = (138176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138176
      case neg =>
        by_cases h : i.val < 138183
        case pos =>
          by_cases h : i.val < 138180
          case pos =>
            by_cases h : i.val < 138178
            case pos =>
              have hir : i = (138177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138177
            case neg =>
              by_cases h : i.val < 138179
              case pos =>
                have hir : i = (138178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138178
              case neg =>
                have hir : i = (138179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138179
          case neg =>
            by_cases h : i.val < 138181
            case pos =>
              have hir : i = (138180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138180
            case neg =>
              by_cases h : i.val < 138182
              case pos =>
                have hir : i = (138181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138181
              case neg =>
                have hir : i = (138182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138182
        case neg =>
          by_cases h : i.val < 138186
          case pos =>
            by_cases h : i.val < 138184
            case pos =>
              have hir : i = (138183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138183
            case neg =>
              by_cases h : i.val < 138185
              case pos =>
                have hir : i = (138184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138184
              case neg =>
                have hir : i = (138185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138185
          case neg =>
            by_cases h : i.val < 138188
            case pos =>
              by_cases h : i.val < 138187
              case pos =>
                have hir : i = (138186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138186
              case neg =>
                have hir : i = (138187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138187
            case neg =>
              by_cases h : i.val < 138189
              case pos =>
                have hir : i = (138188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138188
              case neg =>
                have hir : i = (138189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138189
  case neg =>
    by_cases h : i.val < 138215
    case pos =>
      by_cases h : i.val < 138202
      case pos =>
        by_cases h : i.val < 138196
        case pos =>
          by_cases h : i.val < 138193
          case pos =>
            by_cases h : i.val < 138191
            case pos =>
              have hir : i = (138190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138190
            case neg =>
              by_cases h : i.val < 138192
              case pos =>
                have hir : i = (138191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138191
              case neg =>
                have hir : i = (138192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138192
          case neg =>
            by_cases h : i.val < 138194
            case pos =>
              have hir : i = (138193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138193
            case neg =>
              by_cases h : i.val < 138195
              case pos =>
                have hir : i = (138194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138194
              case neg =>
                have hir : i = (138195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138195
        case neg =>
          by_cases h : i.val < 138199
          case pos =>
            by_cases h : i.val < 138197
            case pos =>
              have hir : i = (138196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138196
            case neg =>
              by_cases h : i.val < 138198
              case pos =>
                have hir : i = (138197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138197
              case neg =>
                have hir : i = (138198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138198
          case neg =>
            by_cases h : i.val < 138200
            case pos =>
              have hir : i = (138199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138199
            case neg =>
              by_cases h : i.val < 138201
              case pos =>
                have hir : i = (138200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138200
              case neg =>
                have hir : i = (138201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138201
      case neg =>
        by_cases h : i.val < 138208
        case pos =>
          by_cases h : i.val < 138205
          case pos =>
            by_cases h : i.val < 138203
            case pos =>
              have hir : i = (138202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138202
            case neg =>
              by_cases h : i.val < 138204
              case pos =>
                have hir : i = (138203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138203
              case neg =>
                have hir : i = (138204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138204
          case neg =>
            by_cases h : i.val < 138206
            case pos =>
              have hir : i = (138205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138205
            case neg =>
              by_cases h : i.val < 138207
              case pos =>
                have hir : i = (138206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138206
              case neg =>
                have hir : i = (138207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138207
        case neg =>
          by_cases h : i.val < 138211
          case pos =>
            by_cases h : i.val < 138209
            case pos =>
              have hir : i = (138208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138208
            case neg =>
              by_cases h : i.val < 138210
              case pos =>
                have hir : i = (138209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138209
              case neg =>
                have hir : i = (138210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138210
          case neg =>
            by_cases h : i.val < 138213
            case pos =>
              by_cases h : i.val < 138212
              case pos =>
                have hir : i = (138211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138211
              case neg =>
                have hir : i = (138212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138212
            case neg =>
              by_cases h : i.val < 138214
              case pos =>
                have hir : i = (138213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138213
              case neg =>
                have hir : i = (138214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138214
    case neg =>
      by_cases h : i.val < 138227
      case pos =>
        by_cases h : i.val < 138221
        case pos =>
          by_cases h : i.val < 138218
          case pos =>
            by_cases h : i.val < 138216
            case pos =>
              have hir : i = (138215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138215
            case neg =>
              by_cases h : i.val < 138217
              case pos =>
                have hir : i = (138216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138216
              case neg =>
                have hir : i = (138217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138217
          case neg =>
            by_cases h : i.val < 138219
            case pos =>
              have hir : i = (138218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138218
            case neg =>
              by_cases h : i.val < 138220
              case pos =>
                have hir : i = (138219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138219
              case neg =>
                have hir : i = (138220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138220
        case neg =>
          by_cases h : i.val < 138224
          case pos =>
            by_cases h : i.val < 138222
            case pos =>
              have hir : i = (138221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138221
            case neg =>
              by_cases h : i.val < 138223
              case pos =>
                have hir : i = (138222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138222
              case neg =>
                have hir : i = (138223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138223
          case neg =>
            by_cases h : i.val < 138225
            case pos =>
              have hir : i = (138224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138224
            case neg =>
              by_cases h : i.val < 138226
              case pos =>
                have hir : i = (138225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138225
              case neg =>
                have hir : i = (138226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138226
      case neg =>
        by_cases h : i.val < 138233
        case pos =>
          by_cases h : i.val < 138230
          case pos =>
            by_cases h : i.val < 138228
            case pos =>
              have hir : i = (138227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138227
            case neg =>
              by_cases h : i.val < 138229
              case pos =>
                have hir : i = (138228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138228
              case neg =>
                have hir : i = (138229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138229
          case neg =>
            by_cases h : i.val < 138231
            case pos =>
              have hir : i = (138230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138230
            case neg =>
              by_cases h : i.val < 138232
              case pos =>
                have hir : i = (138231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138231
              case neg =>
                have hir : i = (138232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138232
        case neg =>
          by_cases h : i.val < 138236
          case pos =>
            by_cases h : i.val < 138234
            case pos =>
              have hir : i = (138233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138233
            case neg =>
              by_cases h : i.val < 138235
              case pos =>
                have hir : i = (138234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138234
              case neg =>
                have hir : i = (138235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138235
          case neg =>
            by_cases h : i.val < 138238
            case pos =>
              by_cases h : i.val < 138237
              case pos =>
                have hir : i = (138236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138236
              case neg =>
                have hir : i = (138237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138237
            case neg =>
              by_cases h : i.val < 138239
              case pos =>
                have hir : i = (138238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138238
              case neg =>
                have hir : i = (138239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I045

/-- The complete scalar relation interval [138240,138340). -/
theorem I046 (i : Fin 149155) (hlo : 138240 ≤ i.val) (hhi : i.val < 138340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 138290
  case pos =>
    by_cases h : i.val < 138265
    case pos =>
      by_cases h : i.val < 138252
      case pos =>
        by_cases h : i.val < 138246
        case pos =>
          by_cases h : i.val < 138243
          case pos =>
            by_cases h : i.val < 138241
            case pos =>
              have hir : i = (138240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138240
            case neg =>
              by_cases h : i.val < 138242
              case pos =>
                have hir : i = (138241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138241
              case neg =>
                have hir : i = (138242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138242
          case neg =>
            by_cases h : i.val < 138244
            case pos =>
              have hir : i = (138243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138243
            case neg =>
              by_cases h : i.val < 138245
              case pos =>
                have hir : i = (138244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138244
              case neg =>
                have hir : i = (138245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138245
        case neg =>
          by_cases h : i.val < 138249
          case pos =>
            by_cases h : i.val < 138247
            case pos =>
              have hir : i = (138246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138246
            case neg =>
              by_cases h : i.val < 138248
              case pos =>
                have hir : i = (138247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138247
              case neg =>
                have hir : i = (138248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138248
          case neg =>
            by_cases h : i.val < 138250
            case pos =>
              have hir : i = (138249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138249
            case neg =>
              by_cases h : i.val < 138251
              case pos =>
                have hir : i = (138250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138250
              case neg =>
                have hir : i = (138251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138251
      case neg =>
        by_cases h : i.val < 138258
        case pos =>
          by_cases h : i.val < 138255
          case pos =>
            by_cases h : i.val < 138253
            case pos =>
              have hir : i = (138252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138252
            case neg =>
              by_cases h : i.val < 138254
              case pos =>
                have hir : i = (138253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138253
              case neg =>
                have hir : i = (138254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138254
          case neg =>
            by_cases h : i.val < 138256
            case pos =>
              have hir : i = (138255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138255
            case neg =>
              by_cases h : i.val < 138257
              case pos =>
                have hir : i = (138256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138256
              case neg =>
                have hir : i = (138257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138257
        case neg =>
          by_cases h : i.val < 138261
          case pos =>
            by_cases h : i.val < 138259
            case pos =>
              have hir : i = (138258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138258
            case neg =>
              by_cases h : i.val < 138260
              case pos =>
                have hir : i = (138259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138259
              case neg =>
                have hir : i = (138260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138260
          case neg =>
            by_cases h : i.val < 138263
            case pos =>
              by_cases h : i.val < 138262
              case pos =>
                have hir : i = (138261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138261
              case neg =>
                have hir : i = (138262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138262
            case neg =>
              by_cases h : i.val < 138264
              case pos =>
                have hir : i = (138263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138263
              case neg =>
                have hir : i = (138264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138264
    case neg =>
      by_cases h : i.val < 138277
      case pos =>
        by_cases h : i.val < 138271
        case pos =>
          by_cases h : i.val < 138268
          case pos =>
            by_cases h : i.val < 138266
            case pos =>
              have hir : i = (138265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138265
            case neg =>
              by_cases h : i.val < 138267
              case pos =>
                have hir : i = (138266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138266
              case neg =>
                have hir : i = (138267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138267
          case neg =>
            by_cases h : i.val < 138269
            case pos =>
              have hir : i = (138268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138268
            case neg =>
              by_cases h : i.val < 138270
              case pos =>
                have hir : i = (138269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138269
              case neg =>
                have hir : i = (138270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138270
        case neg =>
          by_cases h : i.val < 138274
          case pos =>
            by_cases h : i.val < 138272
            case pos =>
              have hir : i = (138271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138271
            case neg =>
              by_cases h : i.val < 138273
              case pos =>
                have hir : i = (138272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138272
              case neg =>
                have hir : i = (138273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138273
          case neg =>
            by_cases h : i.val < 138275
            case pos =>
              have hir : i = (138274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138274
            case neg =>
              by_cases h : i.val < 138276
              case pos =>
                have hir : i = (138275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138275
              case neg =>
                have hir : i = (138276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138276
      case neg =>
        by_cases h : i.val < 138283
        case pos =>
          by_cases h : i.val < 138280
          case pos =>
            by_cases h : i.val < 138278
            case pos =>
              have hir : i = (138277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138277
            case neg =>
              by_cases h : i.val < 138279
              case pos =>
                have hir : i = (138278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138278
              case neg =>
                have hir : i = (138279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138279
          case neg =>
            by_cases h : i.val < 138281
            case pos =>
              have hir : i = (138280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138280
            case neg =>
              by_cases h : i.val < 138282
              case pos =>
                have hir : i = (138281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138281
              case neg =>
                have hir : i = (138282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138282
        case neg =>
          by_cases h : i.val < 138286
          case pos =>
            by_cases h : i.val < 138284
            case pos =>
              have hir : i = (138283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138283
            case neg =>
              by_cases h : i.val < 138285
              case pos =>
                have hir : i = (138284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138284
              case neg =>
                have hir : i = (138285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138285
          case neg =>
            by_cases h : i.val < 138288
            case pos =>
              by_cases h : i.val < 138287
              case pos =>
                have hir : i = (138286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138286
              case neg =>
                have hir : i = (138287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138287
            case neg =>
              by_cases h : i.val < 138289
              case pos =>
                have hir : i = (138288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138288
              case neg =>
                have hir : i = (138289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138289
  case neg =>
    by_cases h : i.val < 138315
    case pos =>
      by_cases h : i.val < 138302
      case pos =>
        by_cases h : i.val < 138296
        case pos =>
          by_cases h : i.val < 138293
          case pos =>
            by_cases h : i.val < 138291
            case pos =>
              have hir : i = (138290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138290
            case neg =>
              by_cases h : i.val < 138292
              case pos =>
                have hir : i = (138291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138291
              case neg =>
                have hir : i = (138292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138292
          case neg =>
            by_cases h : i.val < 138294
            case pos =>
              have hir : i = (138293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138293
            case neg =>
              by_cases h : i.val < 138295
              case pos =>
                have hir : i = (138294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138294
              case neg =>
                have hir : i = (138295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138295
        case neg =>
          by_cases h : i.val < 138299
          case pos =>
            by_cases h : i.val < 138297
            case pos =>
              have hir : i = (138296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138296
            case neg =>
              by_cases h : i.val < 138298
              case pos =>
                have hir : i = (138297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138297
              case neg =>
                have hir : i = (138298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138298
          case neg =>
            by_cases h : i.val < 138300
            case pos =>
              have hir : i = (138299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138299
            case neg =>
              by_cases h : i.val < 138301
              case pos =>
                have hir : i = (138300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138300
              case neg =>
                have hir : i = (138301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138301
      case neg =>
        by_cases h : i.val < 138308
        case pos =>
          by_cases h : i.val < 138305
          case pos =>
            by_cases h : i.val < 138303
            case pos =>
              have hir : i = (138302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138302
            case neg =>
              by_cases h : i.val < 138304
              case pos =>
                have hir : i = (138303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138303
              case neg =>
                have hir : i = (138304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138304
          case neg =>
            by_cases h : i.val < 138306
            case pos =>
              have hir : i = (138305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138305
            case neg =>
              by_cases h : i.val < 138307
              case pos =>
                have hir : i = (138306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138306
              case neg =>
                have hir : i = (138307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138307
        case neg =>
          by_cases h : i.val < 138311
          case pos =>
            by_cases h : i.val < 138309
            case pos =>
              have hir : i = (138308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138308
            case neg =>
              by_cases h : i.val < 138310
              case pos =>
                have hir : i = (138309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138309
              case neg =>
                have hir : i = (138310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138310
          case neg =>
            by_cases h : i.val < 138313
            case pos =>
              by_cases h : i.val < 138312
              case pos =>
                have hir : i = (138311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138311
              case neg =>
                have hir : i = (138312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138312
            case neg =>
              by_cases h : i.val < 138314
              case pos =>
                have hir : i = (138313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138313
              case neg =>
                have hir : i = (138314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138314
    case neg =>
      by_cases h : i.val < 138327
      case pos =>
        by_cases h : i.val < 138321
        case pos =>
          by_cases h : i.val < 138318
          case pos =>
            by_cases h : i.val < 138316
            case pos =>
              have hir : i = (138315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138315
            case neg =>
              by_cases h : i.val < 138317
              case pos =>
                have hir : i = (138316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138316
              case neg =>
                have hir : i = (138317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138317
          case neg =>
            by_cases h : i.val < 138319
            case pos =>
              have hir : i = (138318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138318
            case neg =>
              by_cases h : i.val < 138320
              case pos =>
                have hir : i = (138319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138319
              case neg =>
                have hir : i = (138320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138320
        case neg =>
          by_cases h : i.val < 138324
          case pos =>
            by_cases h : i.val < 138322
            case pos =>
              have hir : i = (138321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138321
            case neg =>
              by_cases h : i.val < 138323
              case pos =>
                have hir : i = (138322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138322
              case neg =>
                have hir : i = (138323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138323
          case neg =>
            by_cases h : i.val < 138325
            case pos =>
              have hir : i = (138324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138324
            case neg =>
              by_cases h : i.val < 138326
              case pos =>
                have hir : i = (138325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138325
              case neg =>
                have hir : i = (138326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138326
      case neg =>
        by_cases h : i.val < 138333
        case pos =>
          by_cases h : i.val < 138330
          case pos =>
            by_cases h : i.val < 138328
            case pos =>
              have hir : i = (138327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138327
            case neg =>
              by_cases h : i.val < 138329
              case pos =>
                have hir : i = (138328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138328
              case neg =>
                have hir : i = (138329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138329
          case neg =>
            by_cases h : i.val < 138331
            case pos =>
              have hir : i = (138330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138330
            case neg =>
              by_cases h : i.val < 138332
              case pos =>
                have hir : i = (138331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138331
              case neg =>
                have hir : i = (138332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138332
        case neg =>
          by_cases h : i.val < 138336
          case pos =>
            by_cases h : i.val < 138334
            case pos =>
              have hir : i = (138333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138333
            case neg =>
              by_cases h : i.val < 138335
              case pos =>
                have hir : i = (138334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138334
              case neg =>
                have hir : i = (138335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138335
          case neg =>
            by_cases h : i.val < 138338
            case pos =>
              by_cases h : i.val < 138337
              case pos =>
                have hir : i = (138336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138336
              case neg =>
                have hir : i = (138337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138337
            case neg =>
              by_cases h : i.val < 138339
              case pos =>
                have hir : i = (138338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138338
              case neg =>
                have hir : i = (138339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I046

/-- The complete scalar relation interval [138340,138440). -/
theorem I047 (i : Fin 149155) (hlo : 138340 ≤ i.val) (hhi : i.val < 138440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 138390
  case pos =>
    by_cases h : i.val < 138365
    case pos =>
      by_cases h : i.val < 138352
      case pos =>
        by_cases h : i.val < 138346
        case pos =>
          by_cases h : i.val < 138343
          case pos =>
            by_cases h : i.val < 138341
            case pos =>
              have hir : i = (138340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138340
            case neg =>
              by_cases h : i.val < 138342
              case pos =>
                have hir : i = (138341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138341
              case neg =>
                have hir : i = (138342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138342
          case neg =>
            by_cases h : i.val < 138344
            case pos =>
              have hir : i = (138343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138343
            case neg =>
              by_cases h : i.val < 138345
              case pos =>
                have hir : i = (138344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138344
              case neg =>
                have hir : i = (138345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138345
        case neg =>
          by_cases h : i.val < 138349
          case pos =>
            by_cases h : i.val < 138347
            case pos =>
              have hir : i = (138346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138346
            case neg =>
              by_cases h : i.val < 138348
              case pos =>
                have hir : i = (138347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138347
              case neg =>
                have hir : i = (138348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138348
          case neg =>
            by_cases h : i.val < 138350
            case pos =>
              have hir : i = (138349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138349
            case neg =>
              by_cases h : i.val < 138351
              case pos =>
                have hir : i = (138350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138350
              case neg =>
                have hir : i = (138351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138351
      case neg =>
        by_cases h : i.val < 138358
        case pos =>
          by_cases h : i.val < 138355
          case pos =>
            by_cases h : i.val < 138353
            case pos =>
              have hir : i = (138352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138352
            case neg =>
              by_cases h : i.val < 138354
              case pos =>
                have hir : i = (138353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138353
              case neg =>
                have hir : i = (138354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138354
          case neg =>
            by_cases h : i.val < 138356
            case pos =>
              have hir : i = (138355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138355
            case neg =>
              by_cases h : i.val < 138357
              case pos =>
                have hir : i = (138356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138356
              case neg =>
                have hir : i = (138357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138357
        case neg =>
          by_cases h : i.val < 138361
          case pos =>
            by_cases h : i.val < 138359
            case pos =>
              have hir : i = (138358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138358
            case neg =>
              by_cases h : i.val < 138360
              case pos =>
                have hir : i = (138359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138359
              case neg =>
                have hir : i = (138360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138360
          case neg =>
            by_cases h : i.val < 138363
            case pos =>
              by_cases h : i.val < 138362
              case pos =>
                have hir : i = (138361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138361
              case neg =>
                have hir : i = (138362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138362
            case neg =>
              by_cases h : i.val < 138364
              case pos =>
                have hir : i = (138363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138363
              case neg =>
                have hir : i = (138364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138364
    case neg =>
      by_cases h : i.val < 138377
      case pos =>
        by_cases h : i.val < 138371
        case pos =>
          by_cases h : i.val < 138368
          case pos =>
            by_cases h : i.val < 138366
            case pos =>
              have hir : i = (138365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138365
            case neg =>
              by_cases h : i.val < 138367
              case pos =>
                have hir : i = (138366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138366
              case neg =>
                have hir : i = (138367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138367
          case neg =>
            by_cases h : i.val < 138369
            case pos =>
              have hir : i = (138368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138368
            case neg =>
              by_cases h : i.val < 138370
              case pos =>
                have hir : i = (138369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138369
              case neg =>
                have hir : i = (138370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138370
        case neg =>
          by_cases h : i.val < 138374
          case pos =>
            by_cases h : i.val < 138372
            case pos =>
              have hir : i = (138371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138371
            case neg =>
              by_cases h : i.val < 138373
              case pos =>
                have hir : i = (138372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138372
              case neg =>
                have hir : i = (138373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138373
          case neg =>
            by_cases h : i.val < 138375
            case pos =>
              have hir : i = (138374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138374
            case neg =>
              by_cases h : i.val < 138376
              case pos =>
                have hir : i = (138375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138375
              case neg =>
                have hir : i = (138376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138376
      case neg =>
        by_cases h : i.val < 138383
        case pos =>
          by_cases h : i.val < 138380
          case pos =>
            by_cases h : i.val < 138378
            case pos =>
              have hir : i = (138377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138377
            case neg =>
              by_cases h : i.val < 138379
              case pos =>
                have hir : i = (138378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138378
              case neg =>
                have hir : i = (138379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138379
          case neg =>
            by_cases h : i.val < 138381
            case pos =>
              have hir : i = (138380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138380
            case neg =>
              by_cases h : i.val < 138382
              case pos =>
                have hir : i = (138381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138381
              case neg =>
                have hir : i = (138382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138382
        case neg =>
          by_cases h : i.val < 138386
          case pos =>
            by_cases h : i.val < 138384
            case pos =>
              have hir : i = (138383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138383
            case neg =>
              by_cases h : i.val < 138385
              case pos =>
                have hir : i = (138384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138384
              case neg =>
                have hir : i = (138385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138385
          case neg =>
            by_cases h : i.val < 138388
            case pos =>
              by_cases h : i.val < 138387
              case pos =>
                have hir : i = (138386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138386
              case neg =>
                have hir : i = (138387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138387
            case neg =>
              by_cases h : i.val < 138389
              case pos =>
                have hir : i = (138388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138388
              case neg =>
                have hir : i = (138389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138389
  case neg =>
    by_cases h : i.val < 138415
    case pos =>
      by_cases h : i.val < 138402
      case pos =>
        by_cases h : i.val < 138396
        case pos =>
          by_cases h : i.val < 138393
          case pos =>
            by_cases h : i.val < 138391
            case pos =>
              have hir : i = (138390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138390
            case neg =>
              by_cases h : i.val < 138392
              case pos =>
                have hir : i = (138391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138391
              case neg =>
                have hir : i = (138392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138392
          case neg =>
            by_cases h : i.val < 138394
            case pos =>
              have hir : i = (138393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138393
            case neg =>
              by_cases h : i.val < 138395
              case pos =>
                have hir : i = (138394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138394
              case neg =>
                have hir : i = (138395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138395
        case neg =>
          by_cases h : i.val < 138399
          case pos =>
            by_cases h : i.val < 138397
            case pos =>
              have hir : i = (138396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138396
            case neg =>
              by_cases h : i.val < 138398
              case pos =>
                have hir : i = (138397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138397
              case neg =>
                have hir : i = (138398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138398
          case neg =>
            by_cases h : i.val < 138400
            case pos =>
              have hir : i = (138399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138399
            case neg =>
              by_cases h : i.val < 138401
              case pos =>
                have hir : i = (138400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138400
              case neg =>
                have hir : i = (138401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138401
      case neg =>
        by_cases h : i.val < 138408
        case pos =>
          by_cases h : i.val < 138405
          case pos =>
            by_cases h : i.val < 138403
            case pos =>
              have hir : i = (138402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138402
            case neg =>
              by_cases h : i.val < 138404
              case pos =>
                have hir : i = (138403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138403
              case neg =>
                have hir : i = (138404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138404
          case neg =>
            by_cases h : i.val < 138406
            case pos =>
              have hir : i = (138405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138405
            case neg =>
              by_cases h : i.val < 138407
              case pos =>
                have hir : i = (138406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138406
              case neg =>
                have hir : i = (138407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138407
        case neg =>
          by_cases h : i.val < 138411
          case pos =>
            by_cases h : i.val < 138409
            case pos =>
              have hir : i = (138408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138408
            case neg =>
              by_cases h : i.val < 138410
              case pos =>
                have hir : i = (138409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138409
              case neg =>
                have hir : i = (138410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138410
          case neg =>
            by_cases h : i.val < 138413
            case pos =>
              by_cases h : i.val < 138412
              case pos =>
                have hir : i = (138411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138411
              case neg =>
                have hir : i = (138412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138412
            case neg =>
              by_cases h : i.val < 138414
              case pos =>
                have hir : i = (138413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138413
              case neg =>
                have hir : i = (138414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138414
    case neg =>
      by_cases h : i.val < 138427
      case pos =>
        by_cases h : i.val < 138421
        case pos =>
          by_cases h : i.val < 138418
          case pos =>
            by_cases h : i.val < 138416
            case pos =>
              have hir : i = (138415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138415
            case neg =>
              by_cases h : i.val < 138417
              case pos =>
                have hir : i = (138416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138416
              case neg =>
                have hir : i = (138417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138417
          case neg =>
            by_cases h : i.val < 138419
            case pos =>
              have hir : i = (138418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138418
            case neg =>
              by_cases h : i.val < 138420
              case pos =>
                have hir : i = (138419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138419
              case neg =>
                have hir : i = (138420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138420
        case neg =>
          by_cases h : i.val < 138424
          case pos =>
            by_cases h : i.val < 138422
            case pos =>
              have hir : i = (138421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138421
            case neg =>
              by_cases h : i.val < 138423
              case pos =>
                have hir : i = (138422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138422
              case neg =>
                have hir : i = (138423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138423
          case neg =>
            by_cases h : i.val < 138425
            case pos =>
              have hir : i = (138424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138424
            case neg =>
              by_cases h : i.val < 138426
              case pos =>
                have hir : i = (138425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138425
              case neg =>
                have hir : i = (138426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138426
      case neg =>
        by_cases h : i.val < 138433
        case pos =>
          by_cases h : i.val < 138430
          case pos =>
            by_cases h : i.val < 138428
            case pos =>
              have hir : i = (138427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138427
            case neg =>
              by_cases h : i.val < 138429
              case pos =>
                have hir : i = (138428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138428
              case neg =>
                have hir : i = (138429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138429
          case neg =>
            by_cases h : i.val < 138431
            case pos =>
              have hir : i = (138430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138430
            case neg =>
              by_cases h : i.val < 138432
              case pos =>
                have hir : i = (138431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138431
              case neg =>
                have hir : i = (138432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138432
        case neg =>
          by_cases h : i.val < 138436
          case pos =>
            by_cases h : i.val < 138434
            case pos =>
              have hir : i = (138433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138433
            case neg =>
              by_cases h : i.val < 138435
              case pos =>
                have hir : i = (138434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138434
              case neg =>
                have hir : i = (138435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138435
          case neg =>
            by_cases h : i.val < 138438
            case pos =>
              by_cases h : i.val < 138437
              case pos =>
                have hir : i = (138436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138436
              case neg =>
                have hir : i = (138437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138437
            case neg =>
              by_cases h : i.val < 138439
              case pos =>
                have hir : i = (138438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138438
              case neg =>
                have hir : i = (138439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I047

/-- The complete scalar relation interval [138440,138540). -/
theorem I048 (i : Fin 149155) (hlo : 138440 ≤ i.val) (hhi : i.val < 138540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 138490
  case pos =>
    by_cases h : i.val < 138465
    case pos =>
      by_cases h : i.val < 138452
      case pos =>
        by_cases h : i.val < 138446
        case pos =>
          by_cases h : i.val < 138443
          case pos =>
            by_cases h : i.val < 138441
            case pos =>
              have hir : i = (138440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138440
            case neg =>
              by_cases h : i.val < 138442
              case pos =>
                have hir : i = (138441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138441
              case neg =>
                have hir : i = (138442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138442
          case neg =>
            by_cases h : i.val < 138444
            case pos =>
              have hir : i = (138443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138443
            case neg =>
              by_cases h : i.val < 138445
              case pos =>
                have hir : i = (138444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138444
              case neg =>
                have hir : i = (138445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138445
        case neg =>
          by_cases h : i.val < 138449
          case pos =>
            by_cases h : i.val < 138447
            case pos =>
              have hir : i = (138446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138446
            case neg =>
              by_cases h : i.val < 138448
              case pos =>
                have hir : i = (138447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138447
              case neg =>
                have hir : i = (138448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138448
          case neg =>
            by_cases h : i.val < 138450
            case pos =>
              have hir : i = (138449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138449
            case neg =>
              by_cases h : i.val < 138451
              case pos =>
                have hir : i = (138450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138450
              case neg =>
                have hir : i = (138451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138451
      case neg =>
        by_cases h : i.val < 138458
        case pos =>
          by_cases h : i.val < 138455
          case pos =>
            by_cases h : i.val < 138453
            case pos =>
              have hir : i = (138452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138452
            case neg =>
              by_cases h : i.val < 138454
              case pos =>
                have hir : i = (138453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138453
              case neg =>
                have hir : i = (138454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138454
          case neg =>
            by_cases h : i.val < 138456
            case pos =>
              have hir : i = (138455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138455
            case neg =>
              by_cases h : i.val < 138457
              case pos =>
                have hir : i = (138456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138456
              case neg =>
                have hir : i = (138457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138457
        case neg =>
          by_cases h : i.val < 138461
          case pos =>
            by_cases h : i.val < 138459
            case pos =>
              have hir : i = (138458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138458
            case neg =>
              by_cases h : i.val < 138460
              case pos =>
                have hir : i = (138459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138459
              case neg =>
                have hir : i = (138460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138460
          case neg =>
            by_cases h : i.val < 138463
            case pos =>
              by_cases h : i.val < 138462
              case pos =>
                have hir : i = (138461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138461
              case neg =>
                have hir : i = (138462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138462
            case neg =>
              by_cases h : i.val < 138464
              case pos =>
                have hir : i = (138463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138463
              case neg =>
                have hir : i = (138464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138464
    case neg =>
      by_cases h : i.val < 138477
      case pos =>
        by_cases h : i.val < 138471
        case pos =>
          by_cases h : i.val < 138468
          case pos =>
            by_cases h : i.val < 138466
            case pos =>
              have hir : i = (138465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138465
            case neg =>
              by_cases h : i.val < 138467
              case pos =>
                have hir : i = (138466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138466
              case neg =>
                have hir : i = (138467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138467
          case neg =>
            by_cases h : i.val < 138469
            case pos =>
              have hir : i = (138468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138468
            case neg =>
              by_cases h : i.val < 138470
              case pos =>
                have hir : i = (138469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138469
              case neg =>
                have hir : i = (138470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138470
        case neg =>
          by_cases h : i.val < 138474
          case pos =>
            by_cases h : i.val < 138472
            case pos =>
              have hir : i = (138471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138471
            case neg =>
              by_cases h : i.val < 138473
              case pos =>
                have hir : i = (138472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138472
              case neg =>
                have hir : i = (138473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138473
          case neg =>
            by_cases h : i.val < 138475
            case pos =>
              have hir : i = (138474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138474
            case neg =>
              by_cases h : i.val < 138476
              case pos =>
                have hir : i = (138475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138475
              case neg =>
                have hir : i = (138476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138476
      case neg =>
        by_cases h : i.val < 138483
        case pos =>
          by_cases h : i.val < 138480
          case pos =>
            by_cases h : i.val < 138478
            case pos =>
              have hir : i = (138477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138477
            case neg =>
              by_cases h : i.val < 138479
              case pos =>
                have hir : i = (138478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138478
              case neg =>
                have hir : i = (138479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138479
          case neg =>
            by_cases h : i.val < 138481
            case pos =>
              have hir : i = (138480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138480
            case neg =>
              by_cases h : i.val < 138482
              case pos =>
                have hir : i = (138481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138481
              case neg =>
                have hir : i = (138482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138482
        case neg =>
          by_cases h : i.val < 138486
          case pos =>
            by_cases h : i.val < 138484
            case pos =>
              have hir : i = (138483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138483
            case neg =>
              by_cases h : i.val < 138485
              case pos =>
                have hir : i = (138484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138484
              case neg =>
                have hir : i = (138485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138485
          case neg =>
            by_cases h : i.val < 138488
            case pos =>
              by_cases h : i.val < 138487
              case pos =>
                have hir : i = (138486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138486
              case neg =>
                have hir : i = (138487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138487
            case neg =>
              by_cases h : i.val < 138489
              case pos =>
                have hir : i = (138488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138488
              case neg =>
                have hir : i = (138489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138489
  case neg =>
    by_cases h : i.val < 138515
    case pos =>
      by_cases h : i.val < 138502
      case pos =>
        by_cases h : i.val < 138496
        case pos =>
          by_cases h : i.val < 138493
          case pos =>
            by_cases h : i.val < 138491
            case pos =>
              have hir : i = (138490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138490
            case neg =>
              by_cases h : i.val < 138492
              case pos =>
                have hir : i = (138491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138491
              case neg =>
                have hir : i = (138492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138492
          case neg =>
            by_cases h : i.val < 138494
            case pos =>
              have hir : i = (138493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138493
            case neg =>
              by_cases h : i.val < 138495
              case pos =>
                have hir : i = (138494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138494
              case neg =>
                have hir : i = (138495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138495
        case neg =>
          by_cases h : i.val < 138499
          case pos =>
            by_cases h : i.val < 138497
            case pos =>
              have hir : i = (138496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138496
            case neg =>
              by_cases h : i.val < 138498
              case pos =>
                have hir : i = (138497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138497
              case neg =>
                have hir : i = (138498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138498
          case neg =>
            by_cases h : i.val < 138500
            case pos =>
              have hir : i = (138499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138499
            case neg =>
              by_cases h : i.val < 138501
              case pos =>
                have hir : i = (138500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138500
              case neg =>
                have hir : i = (138501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138501
      case neg =>
        by_cases h : i.val < 138508
        case pos =>
          by_cases h : i.val < 138505
          case pos =>
            by_cases h : i.val < 138503
            case pos =>
              have hir : i = (138502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138502
            case neg =>
              by_cases h : i.val < 138504
              case pos =>
                have hir : i = (138503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138503
              case neg =>
                have hir : i = (138504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138504
          case neg =>
            by_cases h : i.val < 138506
            case pos =>
              have hir : i = (138505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138505
            case neg =>
              by_cases h : i.val < 138507
              case pos =>
                have hir : i = (138506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138506
              case neg =>
                have hir : i = (138507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138507
        case neg =>
          by_cases h : i.val < 138511
          case pos =>
            by_cases h : i.val < 138509
            case pos =>
              have hir : i = (138508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138508
            case neg =>
              by_cases h : i.val < 138510
              case pos =>
                have hir : i = (138509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138509
              case neg =>
                have hir : i = (138510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138510
          case neg =>
            by_cases h : i.val < 138513
            case pos =>
              by_cases h : i.val < 138512
              case pos =>
                have hir : i = (138511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138511
              case neg =>
                have hir : i = (138512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138512
            case neg =>
              by_cases h : i.val < 138514
              case pos =>
                have hir : i = (138513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138513
              case neg =>
                have hir : i = (138514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138514
    case neg =>
      by_cases h : i.val < 138527
      case pos =>
        by_cases h : i.val < 138521
        case pos =>
          by_cases h : i.val < 138518
          case pos =>
            by_cases h : i.val < 138516
            case pos =>
              have hir : i = (138515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138515
            case neg =>
              by_cases h : i.val < 138517
              case pos =>
                have hir : i = (138516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138516
              case neg =>
                have hir : i = (138517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138517
          case neg =>
            by_cases h : i.val < 138519
            case pos =>
              have hir : i = (138518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138518
            case neg =>
              by_cases h : i.val < 138520
              case pos =>
                have hir : i = (138519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138519
              case neg =>
                have hir : i = (138520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138520
        case neg =>
          by_cases h : i.val < 138524
          case pos =>
            by_cases h : i.val < 138522
            case pos =>
              have hir : i = (138521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138521
            case neg =>
              by_cases h : i.val < 138523
              case pos =>
                have hir : i = (138522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138522
              case neg =>
                have hir : i = (138523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138523
          case neg =>
            by_cases h : i.val < 138525
            case pos =>
              have hir : i = (138524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138524
            case neg =>
              by_cases h : i.val < 138526
              case pos =>
                have hir : i = (138525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138525
              case neg =>
                have hir : i = (138526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138526
      case neg =>
        by_cases h : i.val < 138533
        case pos =>
          by_cases h : i.val < 138530
          case pos =>
            by_cases h : i.val < 138528
            case pos =>
              have hir : i = (138527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138527
            case neg =>
              by_cases h : i.val < 138529
              case pos =>
                have hir : i = (138528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138528
              case neg =>
                have hir : i = (138529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138529
          case neg =>
            by_cases h : i.val < 138531
            case pos =>
              have hir : i = (138530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138530
            case neg =>
              by_cases h : i.val < 138532
              case pos =>
                have hir : i = (138531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138531
              case neg =>
                have hir : i = (138532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138532
        case neg =>
          by_cases h : i.val < 138536
          case pos =>
            by_cases h : i.val < 138534
            case pos =>
              have hir : i = (138533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138533
            case neg =>
              by_cases h : i.val < 138535
              case pos =>
                have hir : i = (138534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138534
              case neg =>
                have hir : i = (138535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138535
          case neg =>
            by_cases h : i.val < 138538
            case pos =>
              by_cases h : i.val < 138537
              case pos =>
                have hir : i = (138536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138536
              case neg =>
                have hir : i = (138537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138537
            case neg =>
              by_cases h : i.val < 138539
              case pos =>
                have hir : i = (138538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138538
              case neg =>
                have hir : i = (138539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I048

/-- The complete scalar relation interval [138540,138640). -/
theorem I049 (i : Fin 149155) (hlo : 138540 ≤ i.val) (hhi : i.val < 138640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 138590
  case pos =>
    by_cases h : i.val < 138565
    case pos =>
      by_cases h : i.val < 138552
      case pos =>
        by_cases h : i.val < 138546
        case pos =>
          by_cases h : i.val < 138543
          case pos =>
            by_cases h : i.val < 138541
            case pos =>
              have hir : i = (138540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138540
            case neg =>
              by_cases h : i.val < 138542
              case pos =>
                have hir : i = (138541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138541
              case neg =>
                have hir : i = (138542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138542
          case neg =>
            by_cases h : i.val < 138544
            case pos =>
              have hir : i = (138543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138543
            case neg =>
              by_cases h : i.val < 138545
              case pos =>
                have hir : i = (138544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138544
              case neg =>
                have hir : i = (138545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138545
        case neg =>
          by_cases h : i.val < 138549
          case pos =>
            by_cases h : i.val < 138547
            case pos =>
              have hir : i = (138546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138546
            case neg =>
              by_cases h : i.val < 138548
              case pos =>
                have hir : i = (138547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138547
              case neg =>
                have hir : i = (138548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138548
          case neg =>
            by_cases h : i.val < 138550
            case pos =>
              have hir : i = (138549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138549
            case neg =>
              by_cases h : i.val < 138551
              case pos =>
                have hir : i = (138550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138550
              case neg =>
                have hir : i = (138551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138551
      case neg =>
        by_cases h : i.val < 138558
        case pos =>
          by_cases h : i.val < 138555
          case pos =>
            by_cases h : i.val < 138553
            case pos =>
              have hir : i = (138552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138552
            case neg =>
              by_cases h : i.val < 138554
              case pos =>
                have hir : i = (138553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138553
              case neg =>
                have hir : i = (138554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138554
          case neg =>
            by_cases h : i.val < 138556
            case pos =>
              have hir : i = (138555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138555
            case neg =>
              by_cases h : i.val < 138557
              case pos =>
                have hir : i = (138556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138556
              case neg =>
                have hir : i = (138557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138557
        case neg =>
          by_cases h : i.val < 138561
          case pos =>
            by_cases h : i.val < 138559
            case pos =>
              have hir : i = (138558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138558
            case neg =>
              by_cases h : i.val < 138560
              case pos =>
                have hir : i = (138559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138559
              case neg =>
                have hir : i = (138560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138560
          case neg =>
            by_cases h : i.val < 138563
            case pos =>
              by_cases h : i.val < 138562
              case pos =>
                have hir : i = (138561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138561
              case neg =>
                have hir : i = (138562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138562
            case neg =>
              by_cases h : i.val < 138564
              case pos =>
                have hir : i = (138563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138563
              case neg =>
                have hir : i = (138564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138564
    case neg =>
      by_cases h : i.val < 138577
      case pos =>
        by_cases h : i.val < 138571
        case pos =>
          by_cases h : i.val < 138568
          case pos =>
            by_cases h : i.val < 138566
            case pos =>
              have hir : i = (138565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138565
            case neg =>
              by_cases h : i.val < 138567
              case pos =>
                have hir : i = (138566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138566
              case neg =>
                have hir : i = (138567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138567
          case neg =>
            by_cases h : i.val < 138569
            case pos =>
              have hir : i = (138568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138568
            case neg =>
              by_cases h : i.val < 138570
              case pos =>
                have hir : i = (138569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138569
              case neg =>
                have hir : i = (138570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138570
        case neg =>
          by_cases h : i.val < 138574
          case pos =>
            by_cases h : i.val < 138572
            case pos =>
              have hir : i = (138571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138571
            case neg =>
              by_cases h : i.val < 138573
              case pos =>
                have hir : i = (138572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138572
              case neg =>
                have hir : i = (138573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138573
          case neg =>
            by_cases h : i.val < 138575
            case pos =>
              have hir : i = (138574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138574
            case neg =>
              by_cases h : i.val < 138576
              case pos =>
                have hir : i = (138575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138575
              case neg =>
                have hir : i = (138576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138576
      case neg =>
        by_cases h : i.val < 138583
        case pos =>
          by_cases h : i.val < 138580
          case pos =>
            by_cases h : i.val < 138578
            case pos =>
              have hir : i = (138577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138577
            case neg =>
              by_cases h : i.val < 138579
              case pos =>
                have hir : i = (138578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138578
              case neg =>
                have hir : i = (138579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138579
          case neg =>
            by_cases h : i.val < 138581
            case pos =>
              have hir : i = (138580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138580
            case neg =>
              by_cases h : i.val < 138582
              case pos =>
                have hir : i = (138581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138581
              case neg =>
                have hir : i = (138582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138582
        case neg =>
          by_cases h : i.val < 138586
          case pos =>
            by_cases h : i.val < 138584
            case pos =>
              have hir : i = (138583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138583
            case neg =>
              by_cases h : i.val < 138585
              case pos =>
                have hir : i = (138584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138584
              case neg =>
                have hir : i = (138585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138585
          case neg =>
            by_cases h : i.val < 138588
            case pos =>
              by_cases h : i.val < 138587
              case pos =>
                have hir : i = (138586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138586
              case neg =>
                have hir : i = (138587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138587
            case neg =>
              by_cases h : i.val < 138589
              case pos =>
                have hir : i = (138588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138588
              case neg =>
                have hir : i = (138589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138589
  case neg =>
    by_cases h : i.val < 138615
    case pos =>
      by_cases h : i.val < 138602
      case pos =>
        by_cases h : i.val < 138596
        case pos =>
          by_cases h : i.val < 138593
          case pos =>
            by_cases h : i.val < 138591
            case pos =>
              have hir : i = (138590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138590
            case neg =>
              by_cases h : i.val < 138592
              case pos =>
                have hir : i = (138591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138591
              case neg =>
                have hir : i = (138592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138592
          case neg =>
            by_cases h : i.val < 138594
            case pos =>
              have hir : i = (138593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138593
            case neg =>
              by_cases h : i.val < 138595
              case pos =>
                have hir : i = (138594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138594
              case neg =>
                have hir : i = (138595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138595
        case neg =>
          by_cases h : i.val < 138599
          case pos =>
            by_cases h : i.val < 138597
            case pos =>
              have hir : i = (138596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138596
            case neg =>
              by_cases h : i.val < 138598
              case pos =>
                have hir : i = (138597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138597
              case neg =>
                have hir : i = (138598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138598
          case neg =>
            by_cases h : i.val < 138600
            case pos =>
              have hir : i = (138599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138599
            case neg =>
              by_cases h : i.val < 138601
              case pos =>
                have hir : i = (138600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138600
              case neg =>
                have hir : i = (138601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138601
      case neg =>
        by_cases h : i.val < 138608
        case pos =>
          by_cases h : i.val < 138605
          case pos =>
            by_cases h : i.val < 138603
            case pos =>
              have hir : i = (138602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138602
            case neg =>
              by_cases h : i.val < 138604
              case pos =>
                have hir : i = (138603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138603
              case neg =>
                have hir : i = (138604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138604
          case neg =>
            by_cases h : i.val < 138606
            case pos =>
              have hir : i = (138605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138605
            case neg =>
              by_cases h : i.val < 138607
              case pos =>
                have hir : i = (138606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138606
              case neg =>
                have hir : i = (138607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138607
        case neg =>
          by_cases h : i.val < 138611
          case pos =>
            by_cases h : i.val < 138609
            case pos =>
              have hir : i = (138608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138608
            case neg =>
              by_cases h : i.val < 138610
              case pos =>
                have hir : i = (138609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138609
              case neg =>
                have hir : i = (138610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138610
          case neg =>
            by_cases h : i.val < 138613
            case pos =>
              by_cases h : i.val < 138612
              case pos =>
                have hir : i = (138611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138611
              case neg =>
                have hir : i = (138612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138612
            case neg =>
              by_cases h : i.val < 138614
              case pos =>
                have hir : i = (138613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138613
              case neg =>
                have hir : i = (138614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138614
    case neg =>
      by_cases h : i.val < 138627
      case pos =>
        by_cases h : i.val < 138621
        case pos =>
          by_cases h : i.val < 138618
          case pos =>
            by_cases h : i.val < 138616
            case pos =>
              have hir : i = (138615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138615
            case neg =>
              by_cases h : i.val < 138617
              case pos =>
                have hir : i = (138616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138616
              case neg =>
                have hir : i = (138617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138617
          case neg =>
            by_cases h : i.val < 138619
            case pos =>
              have hir : i = (138618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138618
            case neg =>
              by_cases h : i.val < 138620
              case pos =>
                have hir : i = (138619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138619
              case neg =>
                have hir : i = (138620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138620
        case neg =>
          by_cases h : i.val < 138624
          case pos =>
            by_cases h : i.val < 138622
            case pos =>
              have hir : i = (138621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138621
            case neg =>
              by_cases h : i.val < 138623
              case pos =>
                have hir : i = (138622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138622
              case neg =>
                have hir : i = (138623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138623
          case neg =>
            by_cases h : i.val < 138625
            case pos =>
              have hir : i = (138624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138624
            case neg =>
              by_cases h : i.val < 138626
              case pos =>
                have hir : i = (138625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138625
              case neg =>
                have hir : i = (138626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138626
      case neg =>
        by_cases h : i.val < 138633
        case pos =>
          by_cases h : i.val < 138630
          case pos =>
            by_cases h : i.val < 138628
            case pos =>
              have hir : i = (138627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138627
            case neg =>
              by_cases h : i.val < 138629
              case pos =>
                have hir : i = (138628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138628
              case neg =>
                have hir : i = (138629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138629
          case neg =>
            by_cases h : i.val < 138631
            case pos =>
              have hir : i = (138630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138630
            case neg =>
              by_cases h : i.val < 138632
              case pos =>
                have hir : i = (138631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138631
              case neg =>
                have hir : i = (138632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138632
        case neg =>
          by_cases h : i.val < 138636
          case pos =>
            by_cases h : i.val < 138634
            case pos =>
              have hir : i = (138633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_138633
            case neg =>
              by_cases h : i.val < 138635
              case pos =>
                have hir : i = (138634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138634
              case neg =>
                have hir : i = (138635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138635
          case neg =>
            by_cases h : i.val < 138638
            case pos =>
              by_cases h : i.val < 138637
              case pos =>
                have hir : i = (138636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138636
              case neg =>
                have hir : i = (138637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138637
            case neg =>
              by_cases h : i.val < 138639
              case pos =>
                have hir : i = (138638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138638
              case neg =>
                have hir : i = (138639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_138639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I049

end Elkies28.K28ScalarFactorization.Intervals
