import ScalarRows.H079
import ScalarRows.H080
import ScalarRows.H081
import ScalarRows.H082
import ScalarRows.H083
import ScalarRows.H084
import ScalarRows.H085
import ScalarRows.H086
import ScalarRows.H087
import ScalarRows.H088
import ScalarRows.H089

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [141640,141740). -/
theorem I080 (i : Fin 149155) (hlo : 141640 ≤ i.val) (hhi : i.val < 141740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 141690
  case pos =>
    by_cases h : i.val < 141665
    case pos =>
      by_cases h : i.val < 141652
      case pos =>
        by_cases h : i.val < 141646
        case pos =>
          by_cases h : i.val < 141643
          case pos =>
            by_cases h : i.val < 141641
            case pos =>
              have hir : i = (141640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141640
            case neg =>
              by_cases h : i.val < 141642
              case pos =>
                have hir : i = (141641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141641
              case neg =>
                have hir : i = (141642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141642
          case neg =>
            by_cases h : i.val < 141644
            case pos =>
              have hir : i = (141643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141643
            case neg =>
              by_cases h : i.val < 141645
              case pos =>
                have hir : i = (141644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141644
              case neg =>
                have hir : i = (141645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141645
        case neg =>
          by_cases h : i.val < 141649
          case pos =>
            by_cases h : i.val < 141647
            case pos =>
              have hir : i = (141646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141646
            case neg =>
              by_cases h : i.val < 141648
              case pos =>
                have hir : i = (141647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141647
              case neg =>
                have hir : i = (141648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141648
          case neg =>
            by_cases h : i.val < 141650
            case pos =>
              have hir : i = (141649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141649
            case neg =>
              by_cases h : i.val < 141651
              case pos =>
                have hir : i = (141650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141650
              case neg =>
                have hir : i = (141651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141651
      case neg =>
        by_cases h : i.val < 141658
        case pos =>
          by_cases h : i.val < 141655
          case pos =>
            by_cases h : i.val < 141653
            case pos =>
              have hir : i = (141652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141652
            case neg =>
              by_cases h : i.val < 141654
              case pos =>
                have hir : i = (141653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141653
              case neg =>
                have hir : i = (141654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141654
          case neg =>
            by_cases h : i.val < 141656
            case pos =>
              have hir : i = (141655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141655
            case neg =>
              by_cases h : i.val < 141657
              case pos =>
                have hir : i = (141656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141656
              case neg =>
                have hir : i = (141657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141657
        case neg =>
          by_cases h : i.val < 141661
          case pos =>
            by_cases h : i.val < 141659
            case pos =>
              have hir : i = (141658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141658
            case neg =>
              by_cases h : i.val < 141660
              case pos =>
                have hir : i = (141659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141659
              case neg =>
                have hir : i = (141660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141660
          case neg =>
            by_cases h : i.val < 141663
            case pos =>
              by_cases h : i.val < 141662
              case pos =>
                have hir : i = (141661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141661
              case neg =>
                have hir : i = (141662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141662
            case neg =>
              by_cases h : i.val < 141664
              case pos =>
                have hir : i = (141663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141663
              case neg =>
                have hir : i = (141664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141664
    case neg =>
      by_cases h : i.val < 141677
      case pos =>
        by_cases h : i.val < 141671
        case pos =>
          by_cases h : i.val < 141668
          case pos =>
            by_cases h : i.val < 141666
            case pos =>
              have hir : i = (141665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141665
            case neg =>
              by_cases h : i.val < 141667
              case pos =>
                have hir : i = (141666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141666
              case neg =>
                have hir : i = (141667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141667
          case neg =>
            by_cases h : i.val < 141669
            case pos =>
              have hir : i = (141668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141668
            case neg =>
              by_cases h : i.val < 141670
              case pos =>
                have hir : i = (141669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141669
              case neg =>
                have hir : i = (141670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141670
        case neg =>
          by_cases h : i.val < 141674
          case pos =>
            by_cases h : i.val < 141672
            case pos =>
              have hir : i = (141671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141671
            case neg =>
              by_cases h : i.val < 141673
              case pos =>
                have hir : i = (141672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141672
              case neg =>
                have hir : i = (141673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141673
          case neg =>
            by_cases h : i.val < 141675
            case pos =>
              have hir : i = (141674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141674
            case neg =>
              by_cases h : i.val < 141676
              case pos =>
                have hir : i = (141675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141675
              case neg =>
                have hir : i = (141676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141676
      case neg =>
        by_cases h : i.val < 141683
        case pos =>
          by_cases h : i.val < 141680
          case pos =>
            by_cases h : i.val < 141678
            case pos =>
              have hir : i = (141677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141677
            case neg =>
              by_cases h : i.val < 141679
              case pos =>
                have hir : i = (141678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141678
              case neg =>
                have hir : i = (141679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141679
          case neg =>
            by_cases h : i.val < 141681
            case pos =>
              have hir : i = (141680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141680
            case neg =>
              by_cases h : i.val < 141682
              case pos =>
                have hir : i = (141681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141681
              case neg =>
                have hir : i = (141682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141682
        case neg =>
          by_cases h : i.val < 141686
          case pos =>
            by_cases h : i.val < 141684
            case pos =>
              have hir : i = (141683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141683
            case neg =>
              by_cases h : i.val < 141685
              case pos =>
                have hir : i = (141684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141684
              case neg =>
                have hir : i = (141685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141685
          case neg =>
            by_cases h : i.val < 141688
            case pos =>
              by_cases h : i.val < 141687
              case pos =>
                have hir : i = (141686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141686
              case neg =>
                have hir : i = (141687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141687
            case neg =>
              by_cases h : i.val < 141689
              case pos =>
                have hir : i = (141688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141688
              case neg =>
                have hir : i = (141689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141689
  case neg =>
    by_cases h : i.val < 141715
    case pos =>
      by_cases h : i.val < 141702
      case pos =>
        by_cases h : i.val < 141696
        case pos =>
          by_cases h : i.val < 141693
          case pos =>
            by_cases h : i.val < 141691
            case pos =>
              have hir : i = (141690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141690
            case neg =>
              by_cases h : i.val < 141692
              case pos =>
                have hir : i = (141691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141691
              case neg =>
                have hir : i = (141692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141692
          case neg =>
            by_cases h : i.val < 141694
            case pos =>
              have hir : i = (141693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141693
            case neg =>
              by_cases h : i.val < 141695
              case pos =>
                have hir : i = (141694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141694
              case neg =>
                have hir : i = (141695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141695
        case neg =>
          by_cases h : i.val < 141699
          case pos =>
            by_cases h : i.val < 141697
            case pos =>
              have hir : i = (141696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141696
            case neg =>
              by_cases h : i.val < 141698
              case pos =>
                have hir : i = (141697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141697
              case neg =>
                have hir : i = (141698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141698
          case neg =>
            by_cases h : i.val < 141700
            case pos =>
              have hir : i = (141699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141699
            case neg =>
              by_cases h : i.val < 141701
              case pos =>
                have hir : i = (141700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141700
              case neg =>
                have hir : i = (141701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141701
      case neg =>
        by_cases h : i.val < 141708
        case pos =>
          by_cases h : i.val < 141705
          case pos =>
            by_cases h : i.val < 141703
            case pos =>
              have hir : i = (141702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141702
            case neg =>
              by_cases h : i.val < 141704
              case pos =>
                have hir : i = (141703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141703
              case neg =>
                have hir : i = (141704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141704
          case neg =>
            by_cases h : i.val < 141706
            case pos =>
              have hir : i = (141705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141705
            case neg =>
              by_cases h : i.val < 141707
              case pos =>
                have hir : i = (141706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141706
              case neg =>
                have hir : i = (141707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141707
        case neg =>
          by_cases h : i.val < 141711
          case pos =>
            by_cases h : i.val < 141709
            case pos =>
              have hir : i = (141708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141708
            case neg =>
              by_cases h : i.val < 141710
              case pos =>
                have hir : i = (141709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141709
              case neg =>
                have hir : i = (141710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141710
          case neg =>
            by_cases h : i.val < 141713
            case pos =>
              by_cases h : i.val < 141712
              case pos =>
                have hir : i = (141711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141711
              case neg =>
                have hir : i = (141712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141712
            case neg =>
              by_cases h : i.val < 141714
              case pos =>
                have hir : i = (141713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141713
              case neg =>
                have hir : i = (141714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141714
    case neg =>
      by_cases h : i.val < 141727
      case pos =>
        by_cases h : i.val < 141721
        case pos =>
          by_cases h : i.val < 141718
          case pos =>
            by_cases h : i.val < 141716
            case pos =>
              have hir : i = (141715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141715
            case neg =>
              by_cases h : i.val < 141717
              case pos =>
                have hir : i = (141716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141716
              case neg =>
                have hir : i = (141717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141717
          case neg =>
            by_cases h : i.val < 141719
            case pos =>
              have hir : i = (141718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141718
            case neg =>
              by_cases h : i.val < 141720
              case pos =>
                have hir : i = (141719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141719
              case neg =>
                have hir : i = (141720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141720
        case neg =>
          by_cases h : i.val < 141724
          case pos =>
            by_cases h : i.val < 141722
            case pos =>
              have hir : i = (141721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141721
            case neg =>
              by_cases h : i.val < 141723
              case pos =>
                have hir : i = (141722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141722
              case neg =>
                have hir : i = (141723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141723
          case neg =>
            by_cases h : i.val < 141725
            case pos =>
              have hir : i = (141724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141724
            case neg =>
              by_cases h : i.val < 141726
              case pos =>
                have hir : i = (141725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141725
              case neg =>
                have hir : i = (141726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141726
      case neg =>
        by_cases h : i.val < 141733
        case pos =>
          by_cases h : i.val < 141730
          case pos =>
            by_cases h : i.val < 141728
            case pos =>
              have hir : i = (141727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141727
            case neg =>
              by_cases h : i.val < 141729
              case pos =>
                have hir : i = (141728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141728
              case neg =>
                have hir : i = (141729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141729
          case neg =>
            by_cases h : i.val < 141731
            case pos =>
              have hir : i = (141730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141730
            case neg =>
              by_cases h : i.val < 141732
              case pos =>
                have hir : i = (141731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141731
              case neg =>
                have hir : i = (141732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141732
        case neg =>
          by_cases h : i.val < 141736
          case pos =>
            by_cases h : i.val < 141734
            case pos =>
              have hir : i = (141733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141733
            case neg =>
              by_cases h : i.val < 141735
              case pos =>
                have hir : i = (141734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141734
              case neg =>
                have hir : i = (141735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141735
          case neg =>
            by_cases h : i.val < 141738
            case pos =>
              by_cases h : i.val < 141737
              case pos =>
                have hir : i = (141736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141736
              case neg =>
                have hir : i = (141737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141737
            case neg =>
              by_cases h : i.val < 141739
              case pos =>
                have hir : i = (141738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141738
              case neg =>
                have hir : i = (141739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I080

/-- The complete scalar relation interval [141740,141840). -/
theorem I081 (i : Fin 149155) (hlo : 141740 ≤ i.val) (hhi : i.val < 141840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 141790
  case pos =>
    by_cases h : i.val < 141765
    case pos =>
      by_cases h : i.val < 141752
      case pos =>
        by_cases h : i.val < 141746
        case pos =>
          by_cases h : i.val < 141743
          case pos =>
            by_cases h : i.val < 141741
            case pos =>
              have hir : i = (141740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141740
            case neg =>
              by_cases h : i.val < 141742
              case pos =>
                have hir : i = (141741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141741
              case neg =>
                have hir : i = (141742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141742
          case neg =>
            by_cases h : i.val < 141744
            case pos =>
              have hir : i = (141743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141743
            case neg =>
              by_cases h : i.val < 141745
              case pos =>
                have hir : i = (141744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141744
              case neg =>
                have hir : i = (141745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141745
        case neg =>
          by_cases h : i.val < 141749
          case pos =>
            by_cases h : i.val < 141747
            case pos =>
              have hir : i = (141746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141746
            case neg =>
              by_cases h : i.val < 141748
              case pos =>
                have hir : i = (141747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141747
              case neg =>
                have hir : i = (141748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141748
          case neg =>
            by_cases h : i.val < 141750
            case pos =>
              have hir : i = (141749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141749
            case neg =>
              by_cases h : i.val < 141751
              case pos =>
                have hir : i = (141750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141750
              case neg =>
                have hir : i = (141751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141751
      case neg =>
        by_cases h : i.val < 141758
        case pos =>
          by_cases h : i.val < 141755
          case pos =>
            by_cases h : i.val < 141753
            case pos =>
              have hir : i = (141752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141752
            case neg =>
              by_cases h : i.val < 141754
              case pos =>
                have hir : i = (141753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141753
              case neg =>
                have hir : i = (141754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141754
          case neg =>
            by_cases h : i.val < 141756
            case pos =>
              have hir : i = (141755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141755
            case neg =>
              by_cases h : i.val < 141757
              case pos =>
                have hir : i = (141756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141756
              case neg =>
                have hir : i = (141757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141757
        case neg =>
          by_cases h : i.val < 141761
          case pos =>
            by_cases h : i.val < 141759
            case pos =>
              have hir : i = (141758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141758
            case neg =>
              by_cases h : i.val < 141760
              case pos =>
                have hir : i = (141759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141759
              case neg =>
                have hir : i = (141760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141760
          case neg =>
            by_cases h : i.val < 141763
            case pos =>
              by_cases h : i.val < 141762
              case pos =>
                have hir : i = (141761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141761
              case neg =>
                have hir : i = (141762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141762
            case neg =>
              by_cases h : i.val < 141764
              case pos =>
                have hir : i = (141763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141763
              case neg =>
                have hir : i = (141764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141764
    case neg =>
      by_cases h : i.val < 141777
      case pos =>
        by_cases h : i.val < 141771
        case pos =>
          by_cases h : i.val < 141768
          case pos =>
            by_cases h : i.val < 141766
            case pos =>
              have hir : i = (141765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141765
            case neg =>
              by_cases h : i.val < 141767
              case pos =>
                have hir : i = (141766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141766
              case neg =>
                have hir : i = (141767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141767
          case neg =>
            by_cases h : i.val < 141769
            case pos =>
              have hir : i = (141768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141768
            case neg =>
              by_cases h : i.val < 141770
              case pos =>
                have hir : i = (141769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141769
              case neg =>
                have hir : i = (141770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141770
        case neg =>
          by_cases h : i.val < 141774
          case pos =>
            by_cases h : i.val < 141772
            case pos =>
              have hir : i = (141771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141771
            case neg =>
              by_cases h : i.val < 141773
              case pos =>
                have hir : i = (141772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141772
              case neg =>
                have hir : i = (141773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141773
          case neg =>
            by_cases h : i.val < 141775
            case pos =>
              have hir : i = (141774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141774
            case neg =>
              by_cases h : i.val < 141776
              case pos =>
                have hir : i = (141775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141775
              case neg =>
                have hir : i = (141776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141776
      case neg =>
        by_cases h : i.val < 141783
        case pos =>
          by_cases h : i.val < 141780
          case pos =>
            by_cases h : i.val < 141778
            case pos =>
              have hir : i = (141777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141777
            case neg =>
              by_cases h : i.val < 141779
              case pos =>
                have hir : i = (141778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141778
              case neg =>
                have hir : i = (141779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141779
          case neg =>
            by_cases h : i.val < 141781
            case pos =>
              have hir : i = (141780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141780
            case neg =>
              by_cases h : i.val < 141782
              case pos =>
                have hir : i = (141781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141781
              case neg =>
                have hir : i = (141782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141782
        case neg =>
          by_cases h : i.val < 141786
          case pos =>
            by_cases h : i.val < 141784
            case pos =>
              have hir : i = (141783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141783
            case neg =>
              by_cases h : i.val < 141785
              case pos =>
                have hir : i = (141784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141784
              case neg =>
                have hir : i = (141785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141785
          case neg =>
            by_cases h : i.val < 141788
            case pos =>
              by_cases h : i.val < 141787
              case pos =>
                have hir : i = (141786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141786
              case neg =>
                have hir : i = (141787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141787
            case neg =>
              by_cases h : i.val < 141789
              case pos =>
                have hir : i = (141788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141788
              case neg =>
                have hir : i = (141789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141789
  case neg =>
    by_cases h : i.val < 141815
    case pos =>
      by_cases h : i.val < 141802
      case pos =>
        by_cases h : i.val < 141796
        case pos =>
          by_cases h : i.val < 141793
          case pos =>
            by_cases h : i.val < 141791
            case pos =>
              have hir : i = (141790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141790
            case neg =>
              by_cases h : i.val < 141792
              case pos =>
                have hir : i = (141791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141791
              case neg =>
                have hir : i = (141792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141792
          case neg =>
            by_cases h : i.val < 141794
            case pos =>
              have hir : i = (141793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141793
            case neg =>
              by_cases h : i.val < 141795
              case pos =>
                have hir : i = (141794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141794
              case neg =>
                have hir : i = (141795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141795
        case neg =>
          by_cases h : i.val < 141799
          case pos =>
            by_cases h : i.val < 141797
            case pos =>
              have hir : i = (141796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141796
            case neg =>
              by_cases h : i.val < 141798
              case pos =>
                have hir : i = (141797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141797
              case neg =>
                have hir : i = (141798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141798
          case neg =>
            by_cases h : i.val < 141800
            case pos =>
              have hir : i = (141799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141799
            case neg =>
              by_cases h : i.val < 141801
              case pos =>
                have hir : i = (141800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141800
              case neg =>
                have hir : i = (141801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141801
      case neg =>
        by_cases h : i.val < 141808
        case pos =>
          by_cases h : i.val < 141805
          case pos =>
            by_cases h : i.val < 141803
            case pos =>
              have hir : i = (141802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141802
            case neg =>
              by_cases h : i.val < 141804
              case pos =>
                have hir : i = (141803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141803
              case neg =>
                have hir : i = (141804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141804
          case neg =>
            by_cases h : i.val < 141806
            case pos =>
              have hir : i = (141805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141805
            case neg =>
              by_cases h : i.val < 141807
              case pos =>
                have hir : i = (141806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141806
              case neg =>
                have hir : i = (141807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141807
        case neg =>
          by_cases h : i.val < 141811
          case pos =>
            by_cases h : i.val < 141809
            case pos =>
              have hir : i = (141808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141808
            case neg =>
              by_cases h : i.val < 141810
              case pos =>
                have hir : i = (141809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141809
              case neg =>
                have hir : i = (141810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141810
          case neg =>
            by_cases h : i.val < 141813
            case pos =>
              by_cases h : i.val < 141812
              case pos =>
                have hir : i = (141811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141811
              case neg =>
                have hir : i = (141812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141812
            case neg =>
              by_cases h : i.val < 141814
              case pos =>
                have hir : i = (141813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141813
              case neg =>
                have hir : i = (141814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141814
    case neg =>
      by_cases h : i.val < 141827
      case pos =>
        by_cases h : i.val < 141821
        case pos =>
          by_cases h : i.val < 141818
          case pos =>
            by_cases h : i.val < 141816
            case pos =>
              have hir : i = (141815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141815
            case neg =>
              by_cases h : i.val < 141817
              case pos =>
                have hir : i = (141816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141816
              case neg =>
                have hir : i = (141817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141817
          case neg =>
            by_cases h : i.val < 141819
            case pos =>
              have hir : i = (141818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141818
            case neg =>
              by_cases h : i.val < 141820
              case pos =>
                have hir : i = (141819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141819
              case neg =>
                have hir : i = (141820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141820
        case neg =>
          by_cases h : i.val < 141824
          case pos =>
            by_cases h : i.val < 141822
            case pos =>
              have hir : i = (141821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141821
            case neg =>
              by_cases h : i.val < 141823
              case pos =>
                have hir : i = (141822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141822
              case neg =>
                have hir : i = (141823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141823
          case neg =>
            by_cases h : i.val < 141825
            case pos =>
              have hir : i = (141824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141824
            case neg =>
              by_cases h : i.val < 141826
              case pos =>
                have hir : i = (141825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141825
              case neg =>
                have hir : i = (141826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141826
      case neg =>
        by_cases h : i.val < 141833
        case pos =>
          by_cases h : i.val < 141830
          case pos =>
            by_cases h : i.val < 141828
            case pos =>
              have hir : i = (141827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141827
            case neg =>
              by_cases h : i.val < 141829
              case pos =>
                have hir : i = (141828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141828
              case neg =>
                have hir : i = (141829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141829
          case neg =>
            by_cases h : i.val < 141831
            case pos =>
              have hir : i = (141830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141830
            case neg =>
              by_cases h : i.val < 141832
              case pos =>
                have hir : i = (141831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141831
              case neg =>
                have hir : i = (141832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141832
        case neg =>
          by_cases h : i.val < 141836
          case pos =>
            by_cases h : i.val < 141834
            case pos =>
              have hir : i = (141833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141833
            case neg =>
              by_cases h : i.val < 141835
              case pos =>
                have hir : i = (141834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141834
              case neg =>
                have hir : i = (141835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141835
          case neg =>
            by_cases h : i.val < 141838
            case pos =>
              by_cases h : i.val < 141837
              case pos =>
                have hir : i = (141836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141836
              case neg =>
                have hir : i = (141837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141837
            case neg =>
              by_cases h : i.val < 141839
              case pos =>
                have hir : i = (141838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141838
              case neg =>
                have hir : i = (141839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I081

/-- The complete scalar relation interval [141840,141940). -/
theorem I082 (i : Fin 149155) (hlo : 141840 ≤ i.val) (hhi : i.val < 141940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 141890
  case pos =>
    by_cases h : i.val < 141865
    case pos =>
      by_cases h : i.val < 141852
      case pos =>
        by_cases h : i.val < 141846
        case pos =>
          by_cases h : i.val < 141843
          case pos =>
            by_cases h : i.val < 141841
            case pos =>
              have hir : i = (141840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141840
            case neg =>
              by_cases h : i.val < 141842
              case pos =>
                have hir : i = (141841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141841
              case neg =>
                have hir : i = (141842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141842
          case neg =>
            by_cases h : i.val < 141844
            case pos =>
              have hir : i = (141843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141843
            case neg =>
              by_cases h : i.val < 141845
              case pos =>
                have hir : i = (141844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141844
              case neg =>
                have hir : i = (141845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141845
        case neg =>
          by_cases h : i.val < 141849
          case pos =>
            by_cases h : i.val < 141847
            case pos =>
              have hir : i = (141846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141846
            case neg =>
              by_cases h : i.val < 141848
              case pos =>
                have hir : i = (141847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141847
              case neg =>
                have hir : i = (141848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141848
          case neg =>
            by_cases h : i.val < 141850
            case pos =>
              have hir : i = (141849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141849
            case neg =>
              by_cases h : i.val < 141851
              case pos =>
                have hir : i = (141850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141850
              case neg =>
                have hir : i = (141851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141851
      case neg =>
        by_cases h : i.val < 141858
        case pos =>
          by_cases h : i.val < 141855
          case pos =>
            by_cases h : i.val < 141853
            case pos =>
              have hir : i = (141852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141852
            case neg =>
              by_cases h : i.val < 141854
              case pos =>
                have hir : i = (141853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141853
              case neg =>
                have hir : i = (141854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141854
          case neg =>
            by_cases h : i.val < 141856
            case pos =>
              have hir : i = (141855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141855
            case neg =>
              by_cases h : i.val < 141857
              case pos =>
                have hir : i = (141856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141856
              case neg =>
                have hir : i = (141857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141857
        case neg =>
          by_cases h : i.val < 141861
          case pos =>
            by_cases h : i.val < 141859
            case pos =>
              have hir : i = (141858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141858
            case neg =>
              by_cases h : i.val < 141860
              case pos =>
                have hir : i = (141859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141859
              case neg =>
                have hir : i = (141860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141860
          case neg =>
            by_cases h : i.val < 141863
            case pos =>
              by_cases h : i.val < 141862
              case pos =>
                have hir : i = (141861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141861
              case neg =>
                have hir : i = (141862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141862
            case neg =>
              by_cases h : i.val < 141864
              case pos =>
                have hir : i = (141863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141863
              case neg =>
                have hir : i = (141864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141864
    case neg =>
      by_cases h : i.val < 141877
      case pos =>
        by_cases h : i.val < 141871
        case pos =>
          by_cases h : i.val < 141868
          case pos =>
            by_cases h : i.val < 141866
            case pos =>
              have hir : i = (141865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141865
            case neg =>
              by_cases h : i.val < 141867
              case pos =>
                have hir : i = (141866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141866
              case neg =>
                have hir : i = (141867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141867
          case neg =>
            by_cases h : i.val < 141869
            case pos =>
              have hir : i = (141868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141868
            case neg =>
              by_cases h : i.val < 141870
              case pos =>
                have hir : i = (141869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141869
              case neg =>
                have hir : i = (141870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141870
        case neg =>
          by_cases h : i.val < 141874
          case pos =>
            by_cases h : i.val < 141872
            case pos =>
              have hir : i = (141871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141871
            case neg =>
              by_cases h : i.val < 141873
              case pos =>
                have hir : i = (141872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141872
              case neg =>
                have hir : i = (141873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141873
          case neg =>
            by_cases h : i.val < 141875
            case pos =>
              have hir : i = (141874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141874
            case neg =>
              by_cases h : i.val < 141876
              case pos =>
                have hir : i = (141875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141875
              case neg =>
                have hir : i = (141876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141876
      case neg =>
        by_cases h : i.val < 141883
        case pos =>
          by_cases h : i.val < 141880
          case pos =>
            by_cases h : i.val < 141878
            case pos =>
              have hir : i = (141877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141877
            case neg =>
              by_cases h : i.val < 141879
              case pos =>
                have hir : i = (141878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141878
              case neg =>
                have hir : i = (141879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141879
          case neg =>
            by_cases h : i.val < 141881
            case pos =>
              have hir : i = (141880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141880
            case neg =>
              by_cases h : i.val < 141882
              case pos =>
                have hir : i = (141881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141881
              case neg =>
                have hir : i = (141882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141882
        case neg =>
          by_cases h : i.val < 141886
          case pos =>
            by_cases h : i.val < 141884
            case pos =>
              have hir : i = (141883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141883
            case neg =>
              by_cases h : i.val < 141885
              case pos =>
                have hir : i = (141884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141884
              case neg =>
                have hir : i = (141885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141885
          case neg =>
            by_cases h : i.val < 141888
            case pos =>
              by_cases h : i.val < 141887
              case pos =>
                have hir : i = (141886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141886
              case neg =>
                have hir : i = (141887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141887
            case neg =>
              by_cases h : i.val < 141889
              case pos =>
                have hir : i = (141888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141888
              case neg =>
                have hir : i = (141889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141889
  case neg =>
    by_cases h : i.val < 141915
    case pos =>
      by_cases h : i.val < 141902
      case pos =>
        by_cases h : i.val < 141896
        case pos =>
          by_cases h : i.val < 141893
          case pos =>
            by_cases h : i.val < 141891
            case pos =>
              have hir : i = (141890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141890
            case neg =>
              by_cases h : i.val < 141892
              case pos =>
                have hir : i = (141891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141891
              case neg =>
                have hir : i = (141892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141892
          case neg =>
            by_cases h : i.val < 141894
            case pos =>
              have hir : i = (141893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141893
            case neg =>
              by_cases h : i.val < 141895
              case pos =>
                have hir : i = (141894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141894
              case neg =>
                have hir : i = (141895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141895
        case neg =>
          by_cases h : i.val < 141899
          case pos =>
            by_cases h : i.val < 141897
            case pos =>
              have hir : i = (141896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141896
            case neg =>
              by_cases h : i.val < 141898
              case pos =>
                have hir : i = (141897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141897
              case neg =>
                have hir : i = (141898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141898
          case neg =>
            by_cases h : i.val < 141900
            case pos =>
              have hir : i = (141899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141899
            case neg =>
              by_cases h : i.val < 141901
              case pos =>
                have hir : i = (141900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141900
              case neg =>
                have hir : i = (141901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141901
      case neg =>
        by_cases h : i.val < 141908
        case pos =>
          by_cases h : i.val < 141905
          case pos =>
            by_cases h : i.val < 141903
            case pos =>
              have hir : i = (141902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141902
            case neg =>
              by_cases h : i.val < 141904
              case pos =>
                have hir : i = (141903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141903
              case neg =>
                have hir : i = (141904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141904
          case neg =>
            by_cases h : i.val < 141906
            case pos =>
              have hir : i = (141905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141905
            case neg =>
              by_cases h : i.val < 141907
              case pos =>
                have hir : i = (141906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141906
              case neg =>
                have hir : i = (141907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141907
        case neg =>
          by_cases h : i.val < 141911
          case pos =>
            by_cases h : i.val < 141909
            case pos =>
              have hir : i = (141908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141908
            case neg =>
              by_cases h : i.val < 141910
              case pos =>
                have hir : i = (141909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141909
              case neg =>
                have hir : i = (141910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141910
          case neg =>
            by_cases h : i.val < 141913
            case pos =>
              by_cases h : i.val < 141912
              case pos =>
                have hir : i = (141911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141911
              case neg =>
                have hir : i = (141912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141912
            case neg =>
              by_cases h : i.val < 141914
              case pos =>
                have hir : i = (141913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141913
              case neg =>
                have hir : i = (141914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141914
    case neg =>
      by_cases h : i.val < 141927
      case pos =>
        by_cases h : i.val < 141921
        case pos =>
          by_cases h : i.val < 141918
          case pos =>
            by_cases h : i.val < 141916
            case pos =>
              have hir : i = (141915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141915
            case neg =>
              by_cases h : i.val < 141917
              case pos =>
                have hir : i = (141916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141916
              case neg =>
                have hir : i = (141917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141917
          case neg =>
            by_cases h : i.val < 141919
            case pos =>
              have hir : i = (141918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141918
            case neg =>
              by_cases h : i.val < 141920
              case pos =>
                have hir : i = (141919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141919
              case neg =>
                have hir : i = (141920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141920
        case neg =>
          by_cases h : i.val < 141924
          case pos =>
            by_cases h : i.val < 141922
            case pos =>
              have hir : i = (141921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141921
            case neg =>
              by_cases h : i.val < 141923
              case pos =>
                have hir : i = (141922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141922
              case neg =>
                have hir : i = (141923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141923
          case neg =>
            by_cases h : i.val < 141925
            case pos =>
              have hir : i = (141924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141924
            case neg =>
              by_cases h : i.val < 141926
              case pos =>
                have hir : i = (141925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141925
              case neg =>
                have hir : i = (141926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141926
      case neg =>
        by_cases h : i.val < 141933
        case pos =>
          by_cases h : i.val < 141930
          case pos =>
            by_cases h : i.val < 141928
            case pos =>
              have hir : i = (141927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141927
            case neg =>
              by_cases h : i.val < 141929
              case pos =>
                have hir : i = (141928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141928
              case neg =>
                have hir : i = (141929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141929
          case neg =>
            by_cases h : i.val < 141931
            case pos =>
              have hir : i = (141930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141930
            case neg =>
              by_cases h : i.val < 141932
              case pos =>
                have hir : i = (141931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141931
              case neg =>
                have hir : i = (141932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141932
        case neg =>
          by_cases h : i.val < 141936
          case pos =>
            by_cases h : i.val < 141934
            case pos =>
              have hir : i = (141933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141933
            case neg =>
              by_cases h : i.val < 141935
              case pos =>
                have hir : i = (141934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141934
              case neg =>
                have hir : i = (141935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141935
          case neg =>
            by_cases h : i.val < 141938
            case pos =>
              by_cases h : i.val < 141937
              case pos =>
                have hir : i = (141936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141936
              case neg =>
                have hir : i = (141937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141937
            case neg =>
              by_cases h : i.val < 141939
              case pos =>
                have hir : i = (141938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141938
              case neg =>
                have hir : i = (141939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I082

/-- The complete scalar relation interval [141940,142040). -/
theorem I083 (i : Fin 149155) (hlo : 141940 ≤ i.val) (hhi : i.val < 142040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 141990
  case pos =>
    by_cases h : i.val < 141965
    case pos =>
      by_cases h : i.val < 141952
      case pos =>
        by_cases h : i.val < 141946
        case pos =>
          by_cases h : i.val < 141943
          case pos =>
            by_cases h : i.val < 141941
            case pos =>
              have hir : i = (141940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141940
            case neg =>
              by_cases h : i.val < 141942
              case pos =>
                have hir : i = (141941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141941
              case neg =>
                have hir : i = (141942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141942
          case neg =>
            by_cases h : i.val < 141944
            case pos =>
              have hir : i = (141943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141943
            case neg =>
              by_cases h : i.val < 141945
              case pos =>
                have hir : i = (141944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141944
              case neg =>
                have hir : i = (141945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141945
        case neg =>
          by_cases h : i.val < 141949
          case pos =>
            by_cases h : i.val < 141947
            case pos =>
              have hir : i = (141946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141946
            case neg =>
              by_cases h : i.val < 141948
              case pos =>
                have hir : i = (141947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141947
              case neg =>
                have hir : i = (141948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141948
          case neg =>
            by_cases h : i.val < 141950
            case pos =>
              have hir : i = (141949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141949
            case neg =>
              by_cases h : i.val < 141951
              case pos =>
                have hir : i = (141950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141950
              case neg =>
                have hir : i = (141951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141951
      case neg =>
        by_cases h : i.val < 141958
        case pos =>
          by_cases h : i.val < 141955
          case pos =>
            by_cases h : i.val < 141953
            case pos =>
              have hir : i = (141952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141952
            case neg =>
              by_cases h : i.val < 141954
              case pos =>
                have hir : i = (141953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141953
              case neg =>
                have hir : i = (141954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141954
          case neg =>
            by_cases h : i.val < 141956
            case pos =>
              have hir : i = (141955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141955
            case neg =>
              by_cases h : i.val < 141957
              case pos =>
                have hir : i = (141956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141956
              case neg =>
                have hir : i = (141957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141957
        case neg =>
          by_cases h : i.val < 141961
          case pos =>
            by_cases h : i.val < 141959
            case pos =>
              have hir : i = (141958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141958
            case neg =>
              by_cases h : i.val < 141960
              case pos =>
                have hir : i = (141959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141959
              case neg =>
                have hir : i = (141960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141960
          case neg =>
            by_cases h : i.val < 141963
            case pos =>
              by_cases h : i.val < 141962
              case pos =>
                have hir : i = (141961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141961
              case neg =>
                have hir : i = (141962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141962
            case neg =>
              by_cases h : i.val < 141964
              case pos =>
                have hir : i = (141963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141963
              case neg =>
                have hir : i = (141964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141964
    case neg =>
      by_cases h : i.val < 141977
      case pos =>
        by_cases h : i.val < 141971
        case pos =>
          by_cases h : i.val < 141968
          case pos =>
            by_cases h : i.val < 141966
            case pos =>
              have hir : i = (141965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141965
            case neg =>
              by_cases h : i.val < 141967
              case pos =>
                have hir : i = (141966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141966
              case neg =>
                have hir : i = (141967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141967
          case neg =>
            by_cases h : i.val < 141969
            case pos =>
              have hir : i = (141968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141968
            case neg =>
              by_cases h : i.val < 141970
              case pos =>
                have hir : i = (141969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141969
              case neg =>
                have hir : i = (141970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141970
        case neg =>
          by_cases h : i.val < 141974
          case pos =>
            by_cases h : i.val < 141972
            case pos =>
              have hir : i = (141971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141971
            case neg =>
              by_cases h : i.val < 141973
              case pos =>
                have hir : i = (141972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141972
              case neg =>
                have hir : i = (141973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141973
          case neg =>
            by_cases h : i.val < 141975
            case pos =>
              have hir : i = (141974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141974
            case neg =>
              by_cases h : i.val < 141976
              case pos =>
                have hir : i = (141975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141975
              case neg =>
                have hir : i = (141976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141976
      case neg =>
        by_cases h : i.val < 141983
        case pos =>
          by_cases h : i.val < 141980
          case pos =>
            by_cases h : i.val < 141978
            case pos =>
              have hir : i = (141977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141977
            case neg =>
              by_cases h : i.val < 141979
              case pos =>
                have hir : i = (141978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141978
              case neg =>
                have hir : i = (141979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141979
          case neg =>
            by_cases h : i.val < 141981
            case pos =>
              have hir : i = (141980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141980
            case neg =>
              by_cases h : i.val < 141982
              case pos =>
                have hir : i = (141981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141981
              case neg =>
                have hir : i = (141982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141982
        case neg =>
          by_cases h : i.val < 141986
          case pos =>
            by_cases h : i.val < 141984
            case pos =>
              have hir : i = (141983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141983
            case neg =>
              by_cases h : i.val < 141985
              case pos =>
                have hir : i = (141984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141984
              case neg =>
                have hir : i = (141985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141985
          case neg =>
            by_cases h : i.val < 141988
            case pos =>
              by_cases h : i.val < 141987
              case pos =>
                have hir : i = (141986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141986
              case neg =>
                have hir : i = (141987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141987
            case neg =>
              by_cases h : i.val < 141989
              case pos =>
                have hir : i = (141988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141988
              case neg =>
                have hir : i = (141989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141989
  case neg =>
    by_cases h : i.val < 142015
    case pos =>
      by_cases h : i.val < 142002
      case pos =>
        by_cases h : i.val < 141996
        case pos =>
          by_cases h : i.val < 141993
          case pos =>
            by_cases h : i.val < 141991
            case pos =>
              have hir : i = (141990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141990
            case neg =>
              by_cases h : i.val < 141992
              case pos =>
                have hir : i = (141991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141991
              case neg =>
                have hir : i = (141992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141992
          case neg =>
            by_cases h : i.val < 141994
            case pos =>
              have hir : i = (141993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141993
            case neg =>
              by_cases h : i.val < 141995
              case pos =>
                have hir : i = (141994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141994
              case neg =>
                have hir : i = (141995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141995
        case neg =>
          by_cases h : i.val < 141999
          case pos =>
            by_cases h : i.val < 141997
            case pos =>
              have hir : i = (141996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141996
            case neg =>
              by_cases h : i.val < 141998
              case pos =>
                have hir : i = (141997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141997
              case neg =>
                have hir : i = (141998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141998
          case neg =>
            by_cases h : i.val < 142000
            case pos =>
              have hir : i = (141999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141999
            case neg =>
              by_cases h : i.val < 142001
              case pos =>
                have hir : i = (142000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142000
              case neg =>
                have hir : i = (142001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142001
      case neg =>
        by_cases h : i.val < 142008
        case pos =>
          by_cases h : i.val < 142005
          case pos =>
            by_cases h : i.val < 142003
            case pos =>
              have hir : i = (142002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142002
            case neg =>
              by_cases h : i.val < 142004
              case pos =>
                have hir : i = (142003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142003
              case neg =>
                have hir : i = (142004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142004
          case neg =>
            by_cases h : i.val < 142006
            case pos =>
              have hir : i = (142005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142005
            case neg =>
              by_cases h : i.val < 142007
              case pos =>
                have hir : i = (142006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142006
              case neg =>
                have hir : i = (142007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142007
        case neg =>
          by_cases h : i.val < 142011
          case pos =>
            by_cases h : i.val < 142009
            case pos =>
              have hir : i = (142008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142008
            case neg =>
              by_cases h : i.val < 142010
              case pos =>
                have hir : i = (142009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142009
              case neg =>
                have hir : i = (142010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142010
          case neg =>
            by_cases h : i.val < 142013
            case pos =>
              by_cases h : i.val < 142012
              case pos =>
                have hir : i = (142011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142011
              case neg =>
                have hir : i = (142012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142012
            case neg =>
              by_cases h : i.val < 142014
              case pos =>
                have hir : i = (142013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142013
              case neg =>
                have hir : i = (142014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142014
    case neg =>
      by_cases h : i.val < 142027
      case pos =>
        by_cases h : i.val < 142021
        case pos =>
          by_cases h : i.val < 142018
          case pos =>
            by_cases h : i.val < 142016
            case pos =>
              have hir : i = (142015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142015
            case neg =>
              by_cases h : i.val < 142017
              case pos =>
                have hir : i = (142016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142016
              case neg =>
                have hir : i = (142017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142017
          case neg =>
            by_cases h : i.val < 142019
            case pos =>
              have hir : i = (142018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142018
            case neg =>
              by_cases h : i.val < 142020
              case pos =>
                have hir : i = (142019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142019
              case neg =>
                have hir : i = (142020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142020
        case neg =>
          by_cases h : i.val < 142024
          case pos =>
            by_cases h : i.val < 142022
            case pos =>
              have hir : i = (142021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142021
            case neg =>
              by_cases h : i.val < 142023
              case pos =>
                have hir : i = (142022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142022
              case neg =>
                have hir : i = (142023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142023
          case neg =>
            by_cases h : i.val < 142025
            case pos =>
              have hir : i = (142024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142024
            case neg =>
              by_cases h : i.val < 142026
              case pos =>
                have hir : i = (142025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142025
              case neg =>
                have hir : i = (142026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142026
      case neg =>
        by_cases h : i.val < 142033
        case pos =>
          by_cases h : i.val < 142030
          case pos =>
            by_cases h : i.val < 142028
            case pos =>
              have hir : i = (142027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142027
            case neg =>
              by_cases h : i.val < 142029
              case pos =>
                have hir : i = (142028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142028
              case neg =>
                have hir : i = (142029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142029
          case neg =>
            by_cases h : i.val < 142031
            case pos =>
              have hir : i = (142030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142030
            case neg =>
              by_cases h : i.val < 142032
              case pos =>
                have hir : i = (142031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142031
              case neg =>
                have hir : i = (142032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142032
        case neg =>
          by_cases h : i.val < 142036
          case pos =>
            by_cases h : i.val < 142034
            case pos =>
              have hir : i = (142033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142033
            case neg =>
              by_cases h : i.val < 142035
              case pos =>
                have hir : i = (142034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142034
              case neg =>
                have hir : i = (142035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142035
          case neg =>
            by_cases h : i.val < 142038
            case pos =>
              by_cases h : i.val < 142037
              case pos =>
                have hir : i = (142036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142036
              case neg =>
                have hir : i = (142037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142037
            case neg =>
              by_cases h : i.val < 142039
              case pos =>
                have hir : i = (142038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142038
              case neg =>
                have hir : i = (142039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I083

/-- The complete scalar relation interval [142040,142140). -/
theorem I084 (i : Fin 149155) (hlo : 142040 ≤ i.val) (hhi : i.val < 142140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 142090
  case pos =>
    by_cases h : i.val < 142065
    case pos =>
      by_cases h : i.val < 142052
      case pos =>
        by_cases h : i.val < 142046
        case pos =>
          by_cases h : i.val < 142043
          case pos =>
            by_cases h : i.val < 142041
            case pos =>
              have hir : i = (142040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142040
            case neg =>
              by_cases h : i.val < 142042
              case pos =>
                have hir : i = (142041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142041
              case neg =>
                have hir : i = (142042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142042
          case neg =>
            by_cases h : i.val < 142044
            case pos =>
              have hir : i = (142043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142043
            case neg =>
              by_cases h : i.val < 142045
              case pos =>
                have hir : i = (142044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142044
              case neg =>
                have hir : i = (142045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142045
        case neg =>
          by_cases h : i.val < 142049
          case pos =>
            by_cases h : i.val < 142047
            case pos =>
              have hir : i = (142046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142046
            case neg =>
              by_cases h : i.val < 142048
              case pos =>
                have hir : i = (142047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142047
              case neg =>
                have hir : i = (142048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142048
          case neg =>
            by_cases h : i.val < 142050
            case pos =>
              have hir : i = (142049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142049
            case neg =>
              by_cases h : i.val < 142051
              case pos =>
                have hir : i = (142050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142050
              case neg =>
                have hir : i = (142051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142051
      case neg =>
        by_cases h : i.val < 142058
        case pos =>
          by_cases h : i.val < 142055
          case pos =>
            by_cases h : i.val < 142053
            case pos =>
              have hir : i = (142052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142052
            case neg =>
              by_cases h : i.val < 142054
              case pos =>
                have hir : i = (142053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142053
              case neg =>
                have hir : i = (142054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142054
          case neg =>
            by_cases h : i.val < 142056
            case pos =>
              have hir : i = (142055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142055
            case neg =>
              by_cases h : i.val < 142057
              case pos =>
                have hir : i = (142056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142056
              case neg =>
                have hir : i = (142057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142057
        case neg =>
          by_cases h : i.val < 142061
          case pos =>
            by_cases h : i.val < 142059
            case pos =>
              have hir : i = (142058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142058
            case neg =>
              by_cases h : i.val < 142060
              case pos =>
                have hir : i = (142059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142059
              case neg =>
                have hir : i = (142060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142060
          case neg =>
            by_cases h : i.val < 142063
            case pos =>
              by_cases h : i.val < 142062
              case pos =>
                have hir : i = (142061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142061
              case neg =>
                have hir : i = (142062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142062
            case neg =>
              by_cases h : i.val < 142064
              case pos =>
                have hir : i = (142063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142063
              case neg =>
                have hir : i = (142064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142064
    case neg =>
      by_cases h : i.val < 142077
      case pos =>
        by_cases h : i.val < 142071
        case pos =>
          by_cases h : i.val < 142068
          case pos =>
            by_cases h : i.val < 142066
            case pos =>
              have hir : i = (142065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142065
            case neg =>
              by_cases h : i.val < 142067
              case pos =>
                have hir : i = (142066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142066
              case neg =>
                have hir : i = (142067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142067
          case neg =>
            by_cases h : i.val < 142069
            case pos =>
              have hir : i = (142068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142068
            case neg =>
              by_cases h : i.val < 142070
              case pos =>
                have hir : i = (142069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142069
              case neg =>
                have hir : i = (142070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142070
        case neg =>
          by_cases h : i.val < 142074
          case pos =>
            by_cases h : i.val < 142072
            case pos =>
              have hir : i = (142071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142071
            case neg =>
              by_cases h : i.val < 142073
              case pos =>
                have hir : i = (142072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142072
              case neg =>
                have hir : i = (142073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142073
          case neg =>
            by_cases h : i.val < 142075
            case pos =>
              have hir : i = (142074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142074
            case neg =>
              by_cases h : i.val < 142076
              case pos =>
                have hir : i = (142075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142075
              case neg =>
                have hir : i = (142076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142076
      case neg =>
        by_cases h : i.val < 142083
        case pos =>
          by_cases h : i.val < 142080
          case pos =>
            by_cases h : i.val < 142078
            case pos =>
              have hir : i = (142077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142077
            case neg =>
              by_cases h : i.val < 142079
              case pos =>
                have hir : i = (142078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142078
              case neg =>
                have hir : i = (142079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142079
          case neg =>
            by_cases h : i.val < 142081
            case pos =>
              have hir : i = (142080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142080
            case neg =>
              by_cases h : i.val < 142082
              case pos =>
                have hir : i = (142081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142081
              case neg =>
                have hir : i = (142082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142082
        case neg =>
          by_cases h : i.val < 142086
          case pos =>
            by_cases h : i.val < 142084
            case pos =>
              have hir : i = (142083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142083
            case neg =>
              by_cases h : i.val < 142085
              case pos =>
                have hir : i = (142084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142084
              case neg =>
                have hir : i = (142085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142085
          case neg =>
            by_cases h : i.val < 142088
            case pos =>
              by_cases h : i.val < 142087
              case pos =>
                have hir : i = (142086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142086
              case neg =>
                have hir : i = (142087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142087
            case neg =>
              by_cases h : i.val < 142089
              case pos =>
                have hir : i = (142088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142088
              case neg =>
                have hir : i = (142089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142089
  case neg =>
    by_cases h : i.val < 142115
    case pos =>
      by_cases h : i.val < 142102
      case pos =>
        by_cases h : i.val < 142096
        case pos =>
          by_cases h : i.val < 142093
          case pos =>
            by_cases h : i.val < 142091
            case pos =>
              have hir : i = (142090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142090
            case neg =>
              by_cases h : i.val < 142092
              case pos =>
                have hir : i = (142091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142091
              case neg =>
                have hir : i = (142092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142092
          case neg =>
            by_cases h : i.val < 142094
            case pos =>
              have hir : i = (142093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142093
            case neg =>
              by_cases h : i.val < 142095
              case pos =>
                have hir : i = (142094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142094
              case neg =>
                have hir : i = (142095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142095
        case neg =>
          by_cases h : i.val < 142099
          case pos =>
            by_cases h : i.val < 142097
            case pos =>
              have hir : i = (142096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142096
            case neg =>
              by_cases h : i.val < 142098
              case pos =>
                have hir : i = (142097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142097
              case neg =>
                have hir : i = (142098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142098
          case neg =>
            by_cases h : i.val < 142100
            case pos =>
              have hir : i = (142099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142099
            case neg =>
              by_cases h : i.val < 142101
              case pos =>
                have hir : i = (142100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142100
              case neg =>
                have hir : i = (142101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142101
      case neg =>
        by_cases h : i.val < 142108
        case pos =>
          by_cases h : i.val < 142105
          case pos =>
            by_cases h : i.val < 142103
            case pos =>
              have hir : i = (142102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142102
            case neg =>
              by_cases h : i.val < 142104
              case pos =>
                have hir : i = (142103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142103
              case neg =>
                have hir : i = (142104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142104
          case neg =>
            by_cases h : i.val < 142106
            case pos =>
              have hir : i = (142105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142105
            case neg =>
              by_cases h : i.val < 142107
              case pos =>
                have hir : i = (142106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142106
              case neg =>
                have hir : i = (142107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142107
        case neg =>
          by_cases h : i.val < 142111
          case pos =>
            by_cases h : i.val < 142109
            case pos =>
              have hir : i = (142108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142108
            case neg =>
              by_cases h : i.val < 142110
              case pos =>
                have hir : i = (142109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142109
              case neg =>
                have hir : i = (142110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142110
          case neg =>
            by_cases h : i.val < 142113
            case pos =>
              by_cases h : i.val < 142112
              case pos =>
                have hir : i = (142111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142111
              case neg =>
                have hir : i = (142112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142112
            case neg =>
              by_cases h : i.val < 142114
              case pos =>
                have hir : i = (142113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142113
              case neg =>
                have hir : i = (142114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142114
    case neg =>
      by_cases h : i.val < 142127
      case pos =>
        by_cases h : i.val < 142121
        case pos =>
          by_cases h : i.val < 142118
          case pos =>
            by_cases h : i.val < 142116
            case pos =>
              have hir : i = (142115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142115
            case neg =>
              by_cases h : i.val < 142117
              case pos =>
                have hir : i = (142116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142116
              case neg =>
                have hir : i = (142117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142117
          case neg =>
            by_cases h : i.val < 142119
            case pos =>
              have hir : i = (142118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142118
            case neg =>
              by_cases h : i.val < 142120
              case pos =>
                have hir : i = (142119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142119
              case neg =>
                have hir : i = (142120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142120
        case neg =>
          by_cases h : i.val < 142124
          case pos =>
            by_cases h : i.val < 142122
            case pos =>
              have hir : i = (142121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142121
            case neg =>
              by_cases h : i.val < 142123
              case pos =>
                have hir : i = (142122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142122
              case neg =>
                have hir : i = (142123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142123
          case neg =>
            by_cases h : i.val < 142125
            case pos =>
              have hir : i = (142124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142124
            case neg =>
              by_cases h : i.val < 142126
              case pos =>
                have hir : i = (142125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142125
              case neg =>
                have hir : i = (142126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142126
      case neg =>
        by_cases h : i.val < 142133
        case pos =>
          by_cases h : i.val < 142130
          case pos =>
            by_cases h : i.val < 142128
            case pos =>
              have hir : i = (142127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142127
            case neg =>
              by_cases h : i.val < 142129
              case pos =>
                have hir : i = (142128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142128
              case neg =>
                have hir : i = (142129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142129
          case neg =>
            by_cases h : i.val < 142131
            case pos =>
              have hir : i = (142130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142130
            case neg =>
              by_cases h : i.val < 142132
              case pos =>
                have hir : i = (142131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142131
              case neg =>
                have hir : i = (142132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142132
        case neg =>
          by_cases h : i.val < 142136
          case pos =>
            by_cases h : i.val < 142134
            case pos =>
              have hir : i = (142133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142133
            case neg =>
              by_cases h : i.val < 142135
              case pos =>
                have hir : i = (142134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142134
              case neg =>
                have hir : i = (142135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142135
          case neg =>
            by_cases h : i.val < 142138
            case pos =>
              by_cases h : i.val < 142137
              case pos =>
                have hir : i = (142136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142136
              case neg =>
                have hir : i = (142137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142137
            case neg =>
              by_cases h : i.val < 142139
              case pos =>
                have hir : i = (142138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142138
              case neg =>
                have hir : i = (142139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I084

/-- The complete scalar relation interval [142140,142240). -/
theorem I085 (i : Fin 149155) (hlo : 142140 ≤ i.val) (hhi : i.val < 142240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 142190
  case pos =>
    by_cases h : i.val < 142165
    case pos =>
      by_cases h : i.val < 142152
      case pos =>
        by_cases h : i.val < 142146
        case pos =>
          by_cases h : i.val < 142143
          case pos =>
            by_cases h : i.val < 142141
            case pos =>
              have hir : i = (142140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142140
            case neg =>
              by_cases h : i.val < 142142
              case pos =>
                have hir : i = (142141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142141
              case neg =>
                have hir : i = (142142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142142
          case neg =>
            by_cases h : i.val < 142144
            case pos =>
              have hir : i = (142143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142143
            case neg =>
              by_cases h : i.val < 142145
              case pos =>
                have hir : i = (142144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142144
              case neg =>
                have hir : i = (142145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142145
        case neg =>
          by_cases h : i.val < 142149
          case pos =>
            by_cases h : i.val < 142147
            case pos =>
              have hir : i = (142146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142146
            case neg =>
              by_cases h : i.val < 142148
              case pos =>
                have hir : i = (142147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142147
              case neg =>
                have hir : i = (142148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142148
          case neg =>
            by_cases h : i.val < 142150
            case pos =>
              have hir : i = (142149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142149
            case neg =>
              by_cases h : i.val < 142151
              case pos =>
                have hir : i = (142150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142150
              case neg =>
                have hir : i = (142151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142151
      case neg =>
        by_cases h : i.val < 142158
        case pos =>
          by_cases h : i.val < 142155
          case pos =>
            by_cases h : i.val < 142153
            case pos =>
              have hir : i = (142152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142152
            case neg =>
              by_cases h : i.val < 142154
              case pos =>
                have hir : i = (142153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142153
              case neg =>
                have hir : i = (142154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142154
          case neg =>
            by_cases h : i.val < 142156
            case pos =>
              have hir : i = (142155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142155
            case neg =>
              by_cases h : i.val < 142157
              case pos =>
                have hir : i = (142156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142156
              case neg =>
                have hir : i = (142157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142157
        case neg =>
          by_cases h : i.val < 142161
          case pos =>
            by_cases h : i.val < 142159
            case pos =>
              have hir : i = (142158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142158
            case neg =>
              by_cases h : i.val < 142160
              case pos =>
                have hir : i = (142159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142159
              case neg =>
                have hir : i = (142160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142160
          case neg =>
            by_cases h : i.val < 142163
            case pos =>
              by_cases h : i.val < 142162
              case pos =>
                have hir : i = (142161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142161
              case neg =>
                have hir : i = (142162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142162
            case neg =>
              by_cases h : i.val < 142164
              case pos =>
                have hir : i = (142163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142163
              case neg =>
                have hir : i = (142164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142164
    case neg =>
      by_cases h : i.val < 142177
      case pos =>
        by_cases h : i.val < 142171
        case pos =>
          by_cases h : i.val < 142168
          case pos =>
            by_cases h : i.val < 142166
            case pos =>
              have hir : i = (142165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142165
            case neg =>
              by_cases h : i.val < 142167
              case pos =>
                have hir : i = (142166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142166
              case neg =>
                have hir : i = (142167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142167
          case neg =>
            by_cases h : i.val < 142169
            case pos =>
              have hir : i = (142168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142168
            case neg =>
              by_cases h : i.val < 142170
              case pos =>
                have hir : i = (142169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142169
              case neg =>
                have hir : i = (142170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142170
        case neg =>
          by_cases h : i.val < 142174
          case pos =>
            by_cases h : i.val < 142172
            case pos =>
              have hir : i = (142171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142171
            case neg =>
              by_cases h : i.val < 142173
              case pos =>
                have hir : i = (142172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142172
              case neg =>
                have hir : i = (142173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142173
          case neg =>
            by_cases h : i.val < 142175
            case pos =>
              have hir : i = (142174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142174
            case neg =>
              by_cases h : i.val < 142176
              case pos =>
                have hir : i = (142175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142175
              case neg =>
                have hir : i = (142176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142176
      case neg =>
        by_cases h : i.val < 142183
        case pos =>
          by_cases h : i.val < 142180
          case pos =>
            by_cases h : i.val < 142178
            case pos =>
              have hir : i = (142177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142177
            case neg =>
              by_cases h : i.val < 142179
              case pos =>
                have hir : i = (142178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142178
              case neg =>
                have hir : i = (142179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142179
          case neg =>
            by_cases h : i.val < 142181
            case pos =>
              have hir : i = (142180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142180
            case neg =>
              by_cases h : i.val < 142182
              case pos =>
                have hir : i = (142181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142181
              case neg =>
                have hir : i = (142182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142182
        case neg =>
          by_cases h : i.val < 142186
          case pos =>
            by_cases h : i.val < 142184
            case pos =>
              have hir : i = (142183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142183
            case neg =>
              by_cases h : i.val < 142185
              case pos =>
                have hir : i = (142184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142184
              case neg =>
                have hir : i = (142185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142185
          case neg =>
            by_cases h : i.val < 142188
            case pos =>
              by_cases h : i.val < 142187
              case pos =>
                have hir : i = (142186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142186
              case neg =>
                have hir : i = (142187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142187
            case neg =>
              by_cases h : i.val < 142189
              case pos =>
                have hir : i = (142188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142188
              case neg =>
                have hir : i = (142189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142189
  case neg =>
    by_cases h : i.val < 142215
    case pos =>
      by_cases h : i.val < 142202
      case pos =>
        by_cases h : i.val < 142196
        case pos =>
          by_cases h : i.val < 142193
          case pos =>
            by_cases h : i.val < 142191
            case pos =>
              have hir : i = (142190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142190
            case neg =>
              by_cases h : i.val < 142192
              case pos =>
                have hir : i = (142191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142191
              case neg =>
                have hir : i = (142192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142192
          case neg =>
            by_cases h : i.val < 142194
            case pos =>
              have hir : i = (142193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142193
            case neg =>
              by_cases h : i.val < 142195
              case pos =>
                have hir : i = (142194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142194
              case neg =>
                have hir : i = (142195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142195
        case neg =>
          by_cases h : i.val < 142199
          case pos =>
            by_cases h : i.val < 142197
            case pos =>
              have hir : i = (142196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142196
            case neg =>
              by_cases h : i.val < 142198
              case pos =>
                have hir : i = (142197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142197
              case neg =>
                have hir : i = (142198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142198
          case neg =>
            by_cases h : i.val < 142200
            case pos =>
              have hir : i = (142199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142199
            case neg =>
              by_cases h : i.val < 142201
              case pos =>
                have hir : i = (142200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142200
              case neg =>
                have hir : i = (142201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142201
      case neg =>
        by_cases h : i.val < 142208
        case pos =>
          by_cases h : i.val < 142205
          case pos =>
            by_cases h : i.val < 142203
            case pos =>
              have hir : i = (142202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142202
            case neg =>
              by_cases h : i.val < 142204
              case pos =>
                have hir : i = (142203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142203
              case neg =>
                have hir : i = (142204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142204
          case neg =>
            by_cases h : i.val < 142206
            case pos =>
              have hir : i = (142205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142205
            case neg =>
              by_cases h : i.val < 142207
              case pos =>
                have hir : i = (142206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142206
              case neg =>
                have hir : i = (142207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142207
        case neg =>
          by_cases h : i.val < 142211
          case pos =>
            by_cases h : i.val < 142209
            case pos =>
              have hir : i = (142208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142208
            case neg =>
              by_cases h : i.val < 142210
              case pos =>
                have hir : i = (142209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142209
              case neg =>
                have hir : i = (142210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142210
          case neg =>
            by_cases h : i.val < 142213
            case pos =>
              by_cases h : i.val < 142212
              case pos =>
                have hir : i = (142211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142211
              case neg =>
                have hir : i = (142212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142212
            case neg =>
              by_cases h : i.val < 142214
              case pos =>
                have hir : i = (142213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142213
              case neg =>
                have hir : i = (142214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142214
    case neg =>
      by_cases h : i.val < 142227
      case pos =>
        by_cases h : i.val < 142221
        case pos =>
          by_cases h : i.val < 142218
          case pos =>
            by_cases h : i.val < 142216
            case pos =>
              have hir : i = (142215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142215
            case neg =>
              by_cases h : i.val < 142217
              case pos =>
                have hir : i = (142216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142216
              case neg =>
                have hir : i = (142217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142217
          case neg =>
            by_cases h : i.val < 142219
            case pos =>
              have hir : i = (142218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142218
            case neg =>
              by_cases h : i.val < 142220
              case pos =>
                have hir : i = (142219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142219
              case neg =>
                have hir : i = (142220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142220
        case neg =>
          by_cases h : i.val < 142224
          case pos =>
            by_cases h : i.val < 142222
            case pos =>
              have hir : i = (142221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142221
            case neg =>
              by_cases h : i.val < 142223
              case pos =>
                have hir : i = (142222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142222
              case neg =>
                have hir : i = (142223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142223
          case neg =>
            by_cases h : i.val < 142225
            case pos =>
              have hir : i = (142224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142224
            case neg =>
              by_cases h : i.val < 142226
              case pos =>
                have hir : i = (142225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142225
              case neg =>
                have hir : i = (142226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142226
      case neg =>
        by_cases h : i.val < 142233
        case pos =>
          by_cases h : i.val < 142230
          case pos =>
            by_cases h : i.val < 142228
            case pos =>
              have hir : i = (142227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142227
            case neg =>
              by_cases h : i.val < 142229
              case pos =>
                have hir : i = (142228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142228
              case neg =>
                have hir : i = (142229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142229
          case neg =>
            by_cases h : i.val < 142231
            case pos =>
              have hir : i = (142230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142230
            case neg =>
              by_cases h : i.val < 142232
              case pos =>
                have hir : i = (142231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142231
              case neg =>
                have hir : i = (142232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142232
        case neg =>
          by_cases h : i.val < 142236
          case pos =>
            by_cases h : i.val < 142234
            case pos =>
              have hir : i = (142233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142233
            case neg =>
              by_cases h : i.val < 142235
              case pos =>
                have hir : i = (142234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142234
              case neg =>
                have hir : i = (142235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142235
          case neg =>
            by_cases h : i.val < 142238
            case pos =>
              by_cases h : i.val < 142237
              case pos =>
                have hir : i = (142236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142236
              case neg =>
                have hir : i = (142237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142237
            case neg =>
              by_cases h : i.val < 142239
              case pos =>
                have hir : i = (142238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142238
              case neg =>
                have hir : i = (142239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I085

/-- The complete scalar relation interval [142240,142340). -/
theorem I086 (i : Fin 149155) (hlo : 142240 ≤ i.val) (hhi : i.val < 142340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 142290
  case pos =>
    by_cases h : i.val < 142265
    case pos =>
      by_cases h : i.val < 142252
      case pos =>
        by_cases h : i.val < 142246
        case pos =>
          by_cases h : i.val < 142243
          case pos =>
            by_cases h : i.val < 142241
            case pos =>
              have hir : i = (142240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142240
            case neg =>
              by_cases h : i.val < 142242
              case pos =>
                have hir : i = (142241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142241
              case neg =>
                have hir : i = (142242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142242
          case neg =>
            by_cases h : i.val < 142244
            case pos =>
              have hir : i = (142243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142243
            case neg =>
              by_cases h : i.val < 142245
              case pos =>
                have hir : i = (142244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142244
              case neg =>
                have hir : i = (142245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142245
        case neg =>
          by_cases h : i.val < 142249
          case pos =>
            by_cases h : i.val < 142247
            case pos =>
              have hir : i = (142246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142246
            case neg =>
              by_cases h : i.val < 142248
              case pos =>
                have hir : i = (142247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142247
              case neg =>
                have hir : i = (142248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142248
          case neg =>
            by_cases h : i.val < 142250
            case pos =>
              have hir : i = (142249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142249
            case neg =>
              by_cases h : i.val < 142251
              case pos =>
                have hir : i = (142250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142250
              case neg =>
                have hir : i = (142251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142251
      case neg =>
        by_cases h : i.val < 142258
        case pos =>
          by_cases h : i.val < 142255
          case pos =>
            by_cases h : i.val < 142253
            case pos =>
              have hir : i = (142252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142252
            case neg =>
              by_cases h : i.val < 142254
              case pos =>
                have hir : i = (142253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142253
              case neg =>
                have hir : i = (142254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142254
          case neg =>
            by_cases h : i.val < 142256
            case pos =>
              have hir : i = (142255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142255
            case neg =>
              by_cases h : i.val < 142257
              case pos =>
                have hir : i = (142256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142256
              case neg =>
                have hir : i = (142257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142257
        case neg =>
          by_cases h : i.val < 142261
          case pos =>
            by_cases h : i.val < 142259
            case pos =>
              have hir : i = (142258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142258
            case neg =>
              by_cases h : i.val < 142260
              case pos =>
                have hir : i = (142259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142259
              case neg =>
                have hir : i = (142260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142260
          case neg =>
            by_cases h : i.val < 142263
            case pos =>
              by_cases h : i.val < 142262
              case pos =>
                have hir : i = (142261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142261
              case neg =>
                have hir : i = (142262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142262
            case neg =>
              by_cases h : i.val < 142264
              case pos =>
                have hir : i = (142263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142263
              case neg =>
                have hir : i = (142264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142264
    case neg =>
      by_cases h : i.val < 142277
      case pos =>
        by_cases h : i.val < 142271
        case pos =>
          by_cases h : i.val < 142268
          case pos =>
            by_cases h : i.val < 142266
            case pos =>
              have hir : i = (142265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142265
            case neg =>
              by_cases h : i.val < 142267
              case pos =>
                have hir : i = (142266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142266
              case neg =>
                have hir : i = (142267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142267
          case neg =>
            by_cases h : i.val < 142269
            case pos =>
              have hir : i = (142268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142268
            case neg =>
              by_cases h : i.val < 142270
              case pos =>
                have hir : i = (142269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142269
              case neg =>
                have hir : i = (142270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142270
        case neg =>
          by_cases h : i.val < 142274
          case pos =>
            by_cases h : i.val < 142272
            case pos =>
              have hir : i = (142271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142271
            case neg =>
              by_cases h : i.val < 142273
              case pos =>
                have hir : i = (142272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142272
              case neg =>
                have hir : i = (142273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142273
          case neg =>
            by_cases h : i.val < 142275
            case pos =>
              have hir : i = (142274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142274
            case neg =>
              by_cases h : i.val < 142276
              case pos =>
                have hir : i = (142275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142275
              case neg =>
                have hir : i = (142276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142276
      case neg =>
        by_cases h : i.val < 142283
        case pos =>
          by_cases h : i.val < 142280
          case pos =>
            by_cases h : i.val < 142278
            case pos =>
              have hir : i = (142277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142277
            case neg =>
              by_cases h : i.val < 142279
              case pos =>
                have hir : i = (142278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142278
              case neg =>
                have hir : i = (142279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142279
          case neg =>
            by_cases h : i.val < 142281
            case pos =>
              have hir : i = (142280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142280
            case neg =>
              by_cases h : i.val < 142282
              case pos =>
                have hir : i = (142281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142281
              case neg =>
                have hir : i = (142282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142282
        case neg =>
          by_cases h : i.val < 142286
          case pos =>
            by_cases h : i.val < 142284
            case pos =>
              have hir : i = (142283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142283
            case neg =>
              by_cases h : i.val < 142285
              case pos =>
                have hir : i = (142284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142284
              case neg =>
                have hir : i = (142285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142285
          case neg =>
            by_cases h : i.val < 142288
            case pos =>
              by_cases h : i.val < 142287
              case pos =>
                have hir : i = (142286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142286
              case neg =>
                have hir : i = (142287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142287
            case neg =>
              by_cases h : i.val < 142289
              case pos =>
                have hir : i = (142288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142288
              case neg =>
                have hir : i = (142289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142289
  case neg =>
    by_cases h : i.val < 142315
    case pos =>
      by_cases h : i.val < 142302
      case pos =>
        by_cases h : i.val < 142296
        case pos =>
          by_cases h : i.val < 142293
          case pos =>
            by_cases h : i.val < 142291
            case pos =>
              have hir : i = (142290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142290
            case neg =>
              by_cases h : i.val < 142292
              case pos =>
                have hir : i = (142291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142291
              case neg =>
                have hir : i = (142292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142292
          case neg =>
            by_cases h : i.val < 142294
            case pos =>
              have hir : i = (142293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142293
            case neg =>
              by_cases h : i.val < 142295
              case pos =>
                have hir : i = (142294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142294
              case neg =>
                have hir : i = (142295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142295
        case neg =>
          by_cases h : i.val < 142299
          case pos =>
            by_cases h : i.val < 142297
            case pos =>
              have hir : i = (142296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142296
            case neg =>
              by_cases h : i.val < 142298
              case pos =>
                have hir : i = (142297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142297
              case neg =>
                have hir : i = (142298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142298
          case neg =>
            by_cases h : i.val < 142300
            case pos =>
              have hir : i = (142299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142299
            case neg =>
              by_cases h : i.val < 142301
              case pos =>
                have hir : i = (142300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142300
              case neg =>
                have hir : i = (142301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142301
      case neg =>
        by_cases h : i.val < 142308
        case pos =>
          by_cases h : i.val < 142305
          case pos =>
            by_cases h : i.val < 142303
            case pos =>
              have hir : i = (142302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142302
            case neg =>
              by_cases h : i.val < 142304
              case pos =>
                have hir : i = (142303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142303
              case neg =>
                have hir : i = (142304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142304
          case neg =>
            by_cases h : i.val < 142306
            case pos =>
              have hir : i = (142305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142305
            case neg =>
              by_cases h : i.val < 142307
              case pos =>
                have hir : i = (142306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142306
              case neg =>
                have hir : i = (142307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142307
        case neg =>
          by_cases h : i.val < 142311
          case pos =>
            by_cases h : i.val < 142309
            case pos =>
              have hir : i = (142308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142308
            case neg =>
              by_cases h : i.val < 142310
              case pos =>
                have hir : i = (142309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142309
              case neg =>
                have hir : i = (142310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142310
          case neg =>
            by_cases h : i.val < 142313
            case pos =>
              by_cases h : i.val < 142312
              case pos =>
                have hir : i = (142311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142311
              case neg =>
                have hir : i = (142312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142312
            case neg =>
              by_cases h : i.val < 142314
              case pos =>
                have hir : i = (142313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142313
              case neg =>
                have hir : i = (142314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142314
    case neg =>
      by_cases h : i.val < 142327
      case pos =>
        by_cases h : i.val < 142321
        case pos =>
          by_cases h : i.val < 142318
          case pos =>
            by_cases h : i.val < 142316
            case pos =>
              have hir : i = (142315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142315
            case neg =>
              by_cases h : i.val < 142317
              case pos =>
                have hir : i = (142316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142316
              case neg =>
                have hir : i = (142317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142317
          case neg =>
            by_cases h : i.val < 142319
            case pos =>
              have hir : i = (142318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142318
            case neg =>
              by_cases h : i.val < 142320
              case pos =>
                have hir : i = (142319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142319
              case neg =>
                have hir : i = (142320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142320
        case neg =>
          by_cases h : i.val < 142324
          case pos =>
            by_cases h : i.val < 142322
            case pos =>
              have hir : i = (142321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142321
            case neg =>
              by_cases h : i.val < 142323
              case pos =>
                have hir : i = (142322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142322
              case neg =>
                have hir : i = (142323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142323
          case neg =>
            by_cases h : i.val < 142325
            case pos =>
              have hir : i = (142324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142324
            case neg =>
              by_cases h : i.val < 142326
              case pos =>
                have hir : i = (142325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142325
              case neg =>
                have hir : i = (142326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142326
      case neg =>
        by_cases h : i.val < 142333
        case pos =>
          by_cases h : i.val < 142330
          case pos =>
            by_cases h : i.val < 142328
            case pos =>
              have hir : i = (142327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142327
            case neg =>
              by_cases h : i.val < 142329
              case pos =>
                have hir : i = (142328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142328
              case neg =>
                have hir : i = (142329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142329
          case neg =>
            by_cases h : i.val < 142331
            case pos =>
              have hir : i = (142330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142330
            case neg =>
              by_cases h : i.val < 142332
              case pos =>
                have hir : i = (142331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142331
              case neg =>
                have hir : i = (142332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142332
        case neg =>
          by_cases h : i.val < 142336
          case pos =>
            by_cases h : i.val < 142334
            case pos =>
              have hir : i = (142333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142333
            case neg =>
              by_cases h : i.val < 142335
              case pos =>
                have hir : i = (142334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142334
              case neg =>
                have hir : i = (142335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142335
          case neg =>
            by_cases h : i.val < 142338
            case pos =>
              by_cases h : i.val < 142337
              case pos =>
                have hir : i = (142336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142336
              case neg =>
                have hir : i = (142337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142337
            case neg =>
              by_cases h : i.val < 142339
              case pos =>
                have hir : i = (142338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142338
              case neg =>
                have hir : i = (142339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I086

/-- The complete scalar relation interval [142340,142440). -/
theorem I087 (i : Fin 149155) (hlo : 142340 ≤ i.val) (hhi : i.val < 142440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 142390
  case pos =>
    by_cases h : i.val < 142365
    case pos =>
      by_cases h : i.val < 142352
      case pos =>
        by_cases h : i.val < 142346
        case pos =>
          by_cases h : i.val < 142343
          case pos =>
            by_cases h : i.val < 142341
            case pos =>
              have hir : i = (142340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142340
            case neg =>
              by_cases h : i.val < 142342
              case pos =>
                have hir : i = (142341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142341
              case neg =>
                have hir : i = (142342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142342
          case neg =>
            by_cases h : i.val < 142344
            case pos =>
              have hir : i = (142343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142343
            case neg =>
              by_cases h : i.val < 142345
              case pos =>
                have hir : i = (142344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142344
              case neg =>
                have hir : i = (142345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142345
        case neg =>
          by_cases h : i.val < 142349
          case pos =>
            by_cases h : i.val < 142347
            case pos =>
              have hir : i = (142346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142346
            case neg =>
              by_cases h : i.val < 142348
              case pos =>
                have hir : i = (142347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142347
              case neg =>
                have hir : i = (142348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142348
          case neg =>
            by_cases h : i.val < 142350
            case pos =>
              have hir : i = (142349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142349
            case neg =>
              by_cases h : i.val < 142351
              case pos =>
                have hir : i = (142350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142350
              case neg =>
                have hir : i = (142351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142351
      case neg =>
        by_cases h : i.val < 142358
        case pos =>
          by_cases h : i.val < 142355
          case pos =>
            by_cases h : i.val < 142353
            case pos =>
              have hir : i = (142352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142352
            case neg =>
              by_cases h : i.val < 142354
              case pos =>
                have hir : i = (142353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142353
              case neg =>
                have hir : i = (142354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142354
          case neg =>
            by_cases h : i.val < 142356
            case pos =>
              have hir : i = (142355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142355
            case neg =>
              by_cases h : i.val < 142357
              case pos =>
                have hir : i = (142356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142356
              case neg =>
                have hir : i = (142357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142357
        case neg =>
          by_cases h : i.val < 142361
          case pos =>
            by_cases h : i.val < 142359
            case pos =>
              have hir : i = (142358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142358
            case neg =>
              by_cases h : i.val < 142360
              case pos =>
                have hir : i = (142359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142359
              case neg =>
                have hir : i = (142360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142360
          case neg =>
            by_cases h : i.val < 142363
            case pos =>
              by_cases h : i.val < 142362
              case pos =>
                have hir : i = (142361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142361
              case neg =>
                have hir : i = (142362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142362
            case neg =>
              by_cases h : i.val < 142364
              case pos =>
                have hir : i = (142363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142363
              case neg =>
                have hir : i = (142364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142364
    case neg =>
      by_cases h : i.val < 142377
      case pos =>
        by_cases h : i.val < 142371
        case pos =>
          by_cases h : i.val < 142368
          case pos =>
            by_cases h : i.val < 142366
            case pos =>
              have hir : i = (142365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142365
            case neg =>
              by_cases h : i.val < 142367
              case pos =>
                have hir : i = (142366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142366
              case neg =>
                have hir : i = (142367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142367
          case neg =>
            by_cases h : i.val < 142369
            case pos =>
              have hir : i = (142368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142368
            case neg =>
              by_cases h : i.val < 142370
              case pos =>
                have hir : i = (142369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142369
              case neg =>
                have hir : i = (142370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142370
        case neg =>
          by_cases h : i.val < 142374
          case pos =>
            by_cases h : i.val < 142372
            case pos =>
              have hir : i = (142371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142371
            case neg =>
              by_cases h : i.val < 142373
              case pos =>
                have hir : i = (142372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142372
              case neg =>
                have hir : i = (142373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142373
          case neg =>
            by_cases h : i.val < 142375
            case pos =>
              have hir : i = (142374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142374
            case neg =>
              by_cases h : i.val < 142376
              case pos =>
                have hir : i = (142375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142375
              case neg =>
                have hir : i = (142376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142376
      case neg =>
        by_cases h : i.val < 142383
        case pos =>
          by_cases h : i.val < 142380
          case pos =>
            by_cases h : i.val < 142378
            case pos =>
              have hir : i = (142377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142377
            case neg =>
              by_cases h : i.val < 142379
              case pos =>
                have hir : i = (142378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142378
              case neg =>
                have hir : i = (142379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142379
          case neg =>
            by_cases h : i.val < 142381
            case pos =>
              have hir : i = (142380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142380
            case neg =>
              by_cases h : i.val < 142382
              case pos =>
                have hir : i = (142381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142381
              case neg =>
                have hir : i = (142382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142382
        case neg =>
          by_cases h : i.val < 142386
          case pos =>
            by_cases h : i.val < 142384
            case pos =>
              have hir : i = (142383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142383
            case neg =>
              by_cases h : i.val < 142385
              case pos =>
                have hir : i = (142384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142384
              case neg =>
                have hir : i = (142385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142385
          case neg =>
            by_cases h : i.val < 142388
            case pos =>
              by_cases h : i.val < 142387
              case pos =>
                have hir : i = (142386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142386
              case neg =>
                have hir : i = (142387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142387
            case neg =>
              by_cases h : i.val < 142389
              case pos =>
                have hir : i = (142388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142388
              case neg =>
                have hir : i = (142389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142389
  case neg =>
    by_cases h : i.val < 142415
    case pos =>
      by_cases h : i.val < 142402
      case pos =>
        by_cases h : i.val < 142396
        case pos =>
          by_cases h : i.val < 142393
          case pos =>
            by_cases h : i.val < 142391
            case pos =>
              have hir : i = (142390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142390
            case neg =>
              by_cases h : i.val < 142392
              case pos =>
                have hir : i = (142391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142391
              case neg =>
                have hir : i = (142392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142392
          case neg =>
            by_cases h : i.val < 142394
            case pos =>
              have hir : i = (142393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142393
            case neg =>
              by_cases h : i.val < 142395
              case pos =>
                have hir : i = (142394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142394
              case neg =>
                have hir : i = (142395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142395
        case neg =>
          by_cases h : i.val < 142399
          case pos =>
            by_cases h : i.val < 142397
            case pos =>
              have hir : i = (142396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142396
            case neg =>
              by_cases h : i.val < 142398
              case pos =>
                have hir : i = (142397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142397
              case neg =>
                have hir : i = (142398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142398
          case neg =>
            by_cases h : i.val < 142400
            case pos =>
              have hir : i = (142399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142399
            case neg =>
              by_cases h : i.val < 142401
              case pos =>
                have hir : i = (142400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142400
              case neg =>
                have hir : i = (142401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142401
      case neg =>
        by_cases h : i.val < 142408
        case pos =>
          by_cases h : i.val < 142405
          case pos =>
            by_cases h : i.val < 142403
            case pos =>
              have hir : i = (142402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142402
            case neg =>
              by_cases h : i.val < 142404
              case pos =>
                have hir : i = (142403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142403
              case neg =>
                have hir : i = (142404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142404
          case neg =>
            by_cases h : i.val < 142406
            case pos =>
              have hir : i = (142405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142405
            case neg =>
              by_cases h : i.val < 142407
              case pos =>
                have hir : i = (142406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142406
              case neg =>
                have hir : i = (142407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142407
        case neg =>
          by_cases h : i.val < 142411
          case pos =>
            by_cases h : i.val < 142409
            case pos =>
              have hir : i = (142408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142408
            case neg =>
              by_cases h : i.val < 142410
              case pos =>
                have hir : i = (142409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142409
              case neg =>
                have hir : i = (142410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142410
          case neg =>
            by_cases h : i.val < 142413
            case pos =>
              by_cases h : i.val < 142412
              case pos =>
                have hir : i = (142411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142411
              case neg =>
                have hir : i = (142412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142412
            case neg =>
              by_cases h : i.val < 142414
              case pos =>
                have hir : i = (142413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142413
              case neg =>
                have hir : i = (142414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142414
    case neg =>
      by_cases h : i.val < 142427
      case pos =>
        by_cases h : i.val < 142421
        case pos =>
          by_cases h : i.val < 142418
          case pos =>
            by_cases h : i.val < 142416
            case pos =>
              have hir : i = (142415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142415
            case neg =>
              by_cases h : i.val < 142417
              case pos =>
                have hir : i = (142416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142416
              case neg =>
                have hir : i = (142417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142417
          case neg =>
            by_cases h : i.val < 142419
            case pos =>
              have hir : i = (142418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142418
            case neg =>
              by_cases h : i.val < 142420
              case pos =>
                have hir : i = (142419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142419
              case neg =>
                have hir : i = (142420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142420
        case neg =>
          by_cases h : i.val < 142424
          case pos =>
            by_cases h : i.val < 142422
            case pos =>
              have hir : i = (142421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142421
            case neg =>
              by_cases h : i.val < 142423
              case pos =>
                have hir : i = (142422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142422
              case neg =>
                have hir : i = (142423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142423
          case neg =>
            by_cases h : i.val < 142425
            case pos =>
              have hir : i = (142424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142424
            case neg =>
              by_cases h : i.val < 142426
              case pos =>
                have hir : i = (142425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142425
              case neg =>
                have hir : i = (142426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142426
      case neg =>
        by_cases h : i.val < 142433
        case pos =>
          by_cases h : i.val < 142430
          case pos =>
            by_cases h : i.val < 142428
            case pos =>
              have hir : i = (142427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142427
            case neg =>
              by_cases h : i.val < 142429
              case pos =>
                have hir : i = (142428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142428
              case neg =>
                have hir : i = (142429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142429
          case neg =>
            by_cases h : i.val < 142431
            case pos =>
              have hir : i = (142430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142430
            case neg =>
              by_cases h : i.val < 142432
              case pos =>
                have hir : i = (142431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142431
              case neg =>
                have hir : i = (142432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142432
        case neg =>
          by_cases h : i.val < 142436
          case pos =>
            by_cases h : i.val < 142434
            case pos =>
              have hir : i = (142433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142433
            case neg =>
              by_cases h : i.val < 142435
              case pos =>
                have hir : i = (142434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142434
              case neg =>
                have hir : i = (142435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142435
          case neg =>
            by_cases h : i.val < 142438
            case pos =>
              by_cases h : i.val < 142437
              case pos =>
                have hir : i = (142436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142436
              case neg =>
                have hir : i = (142437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142437
            case neg =>
              by_cases h : i.val < 142439
              case pos =>
                have hir : i = (142438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142438
              case neg =>
                have hir : i = (142439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I087

/-- The complete scalar relation interval [142440,142540). -/
theorem I088 (i : Fin 149155) (hlo : 142440 ≤ i.val) (hhi : i.val < 142540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 142490
  case pos =>
    by_cases h : i.val < 142465
    case pos =>
      by_cases h : i.val < 142452
      case pos =>
        by_cases h : i.val < 142446
        case pos =>
          by_cases h : i.val < 142443
          case pos =>
            by_cases h : i.val < 142441
            case pos =>
              have hir : i = (142440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142440
            case neg =>
              by_cases h : i.val < 142442
              case pos =>
                have hir : i = (142441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142441
              case neg =>
                have hir : i = (142442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142442
          case neg =>
            by_cases h : i.val < 142444
            case pos =>
              have hir : i = (142443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142443
            case neg =>
              by_cases h : i.val < 142445
              case pos =>
                have hir : i = (142444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142444
              case neg =>
                have hir : i = (142445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142445
        case neg =>
          by_cases h : i.val < 142449
          case pos =>
            by_cases h : i.val < 142447
            case pos =>
              have hir : i = (142446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142446
            case neg =>
              by_cases h : i.val < 142448
              case pos =>
                have hir : i = (142447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142447
              case neg =>
                have hir : i = (142448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142448
          case neg =>
            by_cases h : i.val < 142450
            case pos =>
              have hir : i = (142449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142449
            case neg =>
              by_cases h : i.val < 142451
              case pos =>
                have hir : i = (142450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142450
              case neg =>
                have hir : i = (142451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142451
      case neg =>
        by_cases h : i.val < 142458
        case pos =>
          by_cases h : i.val < 142455
          case pos =>
            by_cases h : i.val < 142453
            case pos =>
              have hir : i = (142452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142452
            case neg =>
              by_cases h : i.val < 142454
              case pos =>
                have hir : i = (142453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142453
              case neg =>
                have hir : i = (142454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142454
          case neg =>
            by_cases h : i.val < 142456
            case pos =>
              have hir : i = (142455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142455
            case neg =>
              by_cases h : i.val < 142457
              case pos =>
                have hir : i = (142456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142456
              case neg =>
                have hir : i = (142457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142457
        case neg =>
          by_cases h : i.val < 142461
          case pos =>
            by_cases h : i.val < 142459
            case pos =>
              have hir : i = (142458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142458
            case neg =>
              by_cases h : i.val < 142460
              case pos =>
                have hir : i = (142459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142459
              case neg =>
                have hir : i = (142460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142460
          case neg =>
            by_cases h : i.val < 142463
            case pos =>
              by_cases h : i.val < 142462
              case pos =>
                have hir : i = (142461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142461
              case neg =>
                have hir : i = (142462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142462
            case neg =>
              by_cases h : i.val < 142464
              case pos =>
                have hir : i = (142463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142463
              case neg =>
                have hir : i = (142464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142464
    case neg =>
      by_cases h : i.val < 142477
      case pos =>
        by_cases h : i.val < 142471
        case pos =>
          by_cases h : i.val < 142468
          case pos =>
            by_cases h : i.val < 142466
            case pos =>
              have hir : i = (142465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142465
            case neg =>
              by_cases h : i.val < 142467
              case pos =>
                have hir : i = (142466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142466
              case neg =>
                have hir : i = (142467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142467
          case neg =>
            by_cases h : i.val < 142469
            case pos =>
              have hir : i = (142468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142468
            case neg =>
              by_cases h : i.val < 142470
              case pos =>
                have hir : i = (142469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142469
              case neg =>
                have hir : i = (142470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142470
        case neg =>
          by_cases h : i.val < 142474
          case pos =>
            by_cases h : i.val < 142472
            case pos =>
              have hir : i = (142471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142471
            case neg =>
              by_cases h : i.val < 142473
              case pos =>
                have hir : i = (142472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142472
              case neg =>
                have hir : i = (142473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142473
          case neg =>
            by_cases h : i.val < 142475
            case pos =>
              have hir : i = (142474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142474
            case neg =>
              by_cases h : i.val < 142476
              case pos =>
                have hir : i = (142475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142475
              case neg =>
                have hir : i = (142476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142476
      case neg =>
        by_cases h : i.val < 142483
        case pos =>
          by_cases h : i.val < 142480
          case pos =>
            by_cases h : i.val < 142478
            case pos =>
              have hir : i = (142477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142477
            case neg =>
              by_cases h : i.val < 142479
              case pos =>
                have hir : i = (142478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142478
              case neg =>
                have hir : i = (142479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142479
          case neg =>
            by_cases h : i.val < 142481
            case pos =>
              have hir : i = (142480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142480
            case neg =>
              by_cases h : i.val < 142482
              case pos =>
                have hir : i = (142481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142481
              case neg =>
                have hir : i = (142482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142482
        case neg =>
          by_cases h : i.val < 142486
          case pos =>
            by_cases h : i.val < 142484
            case pos =>
              have hir : i = (142483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142483
            case neg =>
              by_cases h : i.val < 142485
              case pos =>
                have hir : i = (142484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142484
              case neg =>
                have hir : i = (142485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142485
          case neg =>
            by_cases h : i.val < 142488
            case pos =>
              by_cases h : i.val < 142487
              case pos =>
                have hir : i = (142486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142486
              case neg =>
                have hir : i = (142487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142487
            case neg =>
              by_cases h : i.val < 142489
              case pos =>
                have hir : i = (142488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142488
              case neg =>
                have hir : i = (142489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142489
  case neg =>
    by_cases h : i.val < 142515
    case pos =>
      by_cases h : i.val < 142502
      case pos =>
        by_cases h : i.val < 142496
        case pos =>
          by_cases h : i.val < 142493
          case pos =>
            by_cases h : i.val < 142491
            case pos =>
              have hir : i = (142490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142490
            case neg =>
              by_cases h : i.val < 142492
              case pos =>
                have hir : i = (142491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142491
              case neg =>
                have hir : i = (142492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142492
          case neg =>
            by_cases h : i.val < 142494
            case pos =>
              have hir : i = (142493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142493
            case neg =>
              by_cases h : i.val < 142495
              case pos =>
                have hir : i = (142494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142494
              case neg =>
                have hir : i = (142495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142495
        case neg =>
          by_cases h : i.val < 142499
          case pos =>
            by_cases h : i.val < 142497
            case pos =>
              have hir : i = (142496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142496
            case neg =>
              by_cases h : i.val < 142498
              case pos =>
                have hir : i = (142497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142497
              case neg =>
                have hir : i = (142498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142498
          case neg =>
            by_cases h : i.val < 142500
            case pos =>
              have hir : i = (142499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142499
            case neg =>
              by_cases h : i.val < 142501
              case pos =>
                have hir : i = (142500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142500
              case neg =>
                have hir : i = (142501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142501
      case neg =>
        by_cases h : i.val < 142508
        case pos =>
          by_cases h : i.val < 142505
          case pos =>
            by_cases h : i.val < 142503
            case pos =>
              have hir : i = (142502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142502
            case neg =>
              by_cases h : i.val < 142504
              case pos =>
                have hir : i = (142503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142503
              case neg =>
                have hir : i = (142504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142504
          case neg =>
            by_cases h : i.val < 142506
            case pos =>
              have hir : i = (142505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142505
            case neg =>
              by_cases h : i.val < 142507
              case pos =>
                have hir : i = (142506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142506
              case neg =>
                have hir : i = (142507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142507
        case neg =>
          by_cases h : i.val < 142511
          case pos =>
            by_cases h : i.val < 142509
            case pos =>
              have hir : i = (142508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142508
            case neg =>
              by_cases h : i.val < 142510
              case pos =>
                have hir : i = (142509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142509
              case neg =>
                have hir : i = (142510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142510
          case neg =>
            by_cases h : i.val < 142513
            case pos =>
              by_cases h : i.val < 142512
              case pos =>
                have hir : i = (142511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142511
              case neg =>
                have hir : i = (142512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142512
            case neg =>
              by_cases h : i.val < 142514
              case pos =>
                have hir : i = (142513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142513
              case neg =>
                have hir : i = (142514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142514
    case neg =>
      by_cases h : i.val < 142527
      case pos =>
        by_cases h : i.val < 142521
        case pos =>
          by_cases h : i.val < 142518
          case pos =>
            by_cases h : i.val < 142516
            case pos =>
              have hir : i = (142515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142515
            case neg =>
              by_cases h : i.val < 142517
              case pos =>
                have hir : i = (142516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142516
              case neg =>
                have hir : i = (142517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142517
          case neg =>
            by_cases h : i.val < 142519
            case pos =>
              have hir : i = (142518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142518
            case neg =>
              by_cases h : i.val < 142520
              case pos =>
                have hir : i = (142519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142519
              case neg =>
                have hir : i = (142520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142520
        case neg =>
          by_cases h : i.val < 142524
          case pos =>
            by_cases h : i.val < 142522
            case pos =>
              have hir : i = (142521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142521
            case neg =>
              by_cases h : i.val < 142523
              case pos =>
                have hir : i = (142522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142522
              case neg =>
                have hir : i = (142523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142523
          case neg =>
            by_cases h : i.val < 142525
            case pos =>
              have hir : i = (142524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142524
            case neg =>
              by_cases h : i.val < 142526
              case pos =>
                have hir : i = (142525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142525
              case neg =>
                have hir : i = (142526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142526
      case neg =>
        by_cases h : i.val < 142533
        case pos =>
          by_cases h : i.val < 142530
          case pos =>
            by_cases h : i.val < 142528
            case pos =>
              have hir : i = (142527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142527
            case neg =>
              by_cases h : i.val < 142529
              case pos =>
                have hir : i = (142528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142528
              case neg =>
                have hir : i = (142529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142529
          case neg =>
            by_cases h : i.val < 142531
            case pos =>
              have hir : i = (142530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142530
            case neg =>
              by_cases h : i.val < 142532
              case pos =>
                have hir : i = (142531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142531
              case neg =>
                have hir : i = (142532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142532
        case neg =>
          by_cases h : i.val < 142536
          case pos =>
            by_cases h : i.val < 142534
            case pos =>
              have hir : i = (142533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142533
            case neg =>
              by_cases h : i.val < 142535
              case pos =>
                have hir : i = (142534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142534
              case neg =>
                have hir : i = (142535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142535
          case neg =>
            by_cases h : i.val < 142538
            case pos =>
              by_cases h : i.val < 142537
              case pos =>
                have hir : i = (142536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142536
              case neg =>
                have hir : i = (142537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142537
            case neg =>
              by_cases h : i.val < 142539
              case pos =>
                have hir : i = (142538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142538
              case neg =>
                have hir : i = (142539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I088

/-- The complete scalar relation interval [142540,142640). -/
theorem I089 (i : Fin 149155) (hlo : 142540 ≤ i.val) (hhi : i.val < 142640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 142590
  case pos =>
    by_cases h : i.val < 142565
    case pos =>
      by_cases h : i.val < 142552
      case pos =>
        by_cases h : i.val < 142546
        case pos =>
          by_cases h : i.val < 142543
          case pos =>
            by_cases h : i.val < 142541
            case pos =>
              have hir : i = (142540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142540
            case neg =>
              by_cases h : i.val < 142542
              case pos =>
                have hir : i = (142541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142541
              case neg =>
                have hir : i = (142542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142542
          case neg =>
            by_cases h : i.val < 142544
            case pos =>
              have hir : i = (142543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142543
            case neg =>
              by_cases h : i.val < 142545
              case pos =>
                have hir : i = (142544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142544
              case neg =>
                have hir : i = (142545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142545
        case neg =>
          by_cases h : i.val < 142549
          case pos =>
            by_cases h : i.val < 142547
            case pos =>
              have hir : i = (142546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142546
            case neg =>
              by_cases h : i.val < 142548
              case pos =>
                have hir : i = (142547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142547
              case neg =>
                have hir : i = (142548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142548
          case neg =>
            by_cases h : i.val < 142550
            case pos =>
              have hir : i = (142549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142549
            case neg =>
              by_cases h : i.val < 142551
              case pos =>
                have hir : i = (142550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142550
              case neg =>
                have hir : i = (142551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142551
      case neg =>
        by_cases h : i.val < 142558
        case pos =>
          by_cases h : i.val < 142555
          case pos =>
            by_cases h : i.val < 142553
            case pos =>
              have hir : i = (142552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142552
            case neg =>
              by_cases h : i.val < 142554
              case pos =>
                have hir : i = (142553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142553
              case neg =>
                have hir : i = (142554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142554
          case neg =>
            by_cases h : i.val < 142556
            case pos =>
              have hir : i = (142555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142555
            case neg =>
              by_cases h : i.val < 142557
              case pos =>
                have hir : i = (142556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142556
              case neg =>
                have hir : i = (142557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142557
        case neg =>
          by_cases h : i.val < 142561
          case pos =>
            by_cases h : i.val < 142559
            case pos =>
              have hir : i = (142558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142558
            case neg =>
              by_cases h : i.val < 142560
              case pos =>
                have hir : i = (142559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142559
              case neg =>
                have hir : i = (142560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142560
          case neg =>
            by_cases h : i.val < 142563
            case pos =>
              by_cases h : i.val < 142562
              case pos =>
                have hir : i = (142561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142561
              case neg =>
                have hir : i = (142562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142562
            case neg =>
              by_cases h : i.val < 142564
              case pos =>
                have hir : i = (142563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142563
              case neg =>
                have hir : i = (142564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142564
    case neg =>
      by_cases h : i.val < 142577
      case pos =>
        by_cases h : i.val < 142571
        case pos =>
          by_cases h : i.val < 142568
          case pos =>
            by_cases h : i.val < 142566
            case pos =>
              have hir : i = (142565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142565
            case neg =>
              by_cases h : i.val < 142567
              case pos =>
                have hir : i = (142566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142566
              case neg =>
                have hir : i = (142567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142567
          case neg =>
            by_cases h : i.val < 142569
            case pos =>
              have hir : i = (142568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142568
            case neg =>
              by_cases h : i.val < 142570
              case pos =>
                have hir : i = (142569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142569
              case neg =>
                have hir : i = (142570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142570
        case neg =>
          by_cases h : i.val < 142574
          case pos =>
            by_cases h : i.val < 142572
            case pos =>
              have hir : i = (142571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142571
            case neg =>
              by_cases h : i.val < 142573
              case pos =>
                have hir : i = (142572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142572
              case neg =>
                have hir : i = (142573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142573
          case neg =>
            by_cases h : i.val < 142575
            case pos =>
              have hir : i = (142574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142574
            case neg =>
              by_cases h : i.val < 142576
              case pos =>
                have hir : i = (142575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142575
              case neg =>
                have hir : i = (142576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142576
      case neg =>
        by_cases h : i.val < 142583
        case pos =>
          by_cases h : i.val < 142580
          case pos =>
            by_cases h : i.val < 142578
            case pos =>
              have hir : i = (142577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142577
            case neg =>
              by_cases h : i.val < 142579
              case pos =>
                have hir : i = (142578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142578
              case neg =>
                have hir : i = (142579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142579
          case neg =>
            by_cases h : i.val < 142581
            case pos =>
              have hir : i = (142580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142580
            case neg =>
              by_cases h : i.val < 142582
              case pos =>
                have hir : i = (142581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142581
              case neg =>
                have hir : i = (142582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142582
        case neg =>
          by_cases h : i.val < 142586
          case pos =>
            by_cases h : i.val < 142584
            case pos =>
              have hir : i = (142583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142583
            case neg =>
              by_cases h : i.val < 142585
              case pos =>
                have hir : i = (142584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142584
              case neg =>
                have hir : i = (142585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142585
          case neg =>
            by_cases h : i.val < 142588
            case pos =>
              by_cases h : i.val < 142587
              case pos =>
                have hir : i = (142586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142586
              case neg =>
                have hir : i = (142587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142587
            case neg =>
              by_cases h : i.val < 142589
              case pos =>
                have hir : i = (142588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142588
              case neg =>
                have hir : i = (142589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142589
  case neg =>
    by_cases h : i.val < 142615
    case pos =>
      by_cases h : i.val < 142602
      case pos =>
        by_cases h : i.val < 142596
        case pos =>
          by_cases h : i.val < 142593
          case pos =>
            by_cases h : i.val < 142591
            case pos =>
              have hir : i = (142590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142590
            case neg =>
              by_cases h : i.val < 142592
              case pos =>
                have hir : i = (142591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142591
              case neg =>
                have hir : i = (142592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142592
          case neg =>
            by_cases h : i.val < 142594
            case pos =>
              have hir : i = (142593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142593
            case neg =>
              by_cases h : i.val < 142595
              case pos =>
                have hir : i = (142594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142594
              case neg =>
                have hir : i = (142595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142595
        case neg =>
          by_cases h : i.val < 142599
          case pos =>
            by_cases h : i.val < 142597
            case pos =>
              have hir : i = (142596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142596
            case neg =>
              by_cases h : i.val < 142598
              case pos =>
                have hir : i = (142597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142597
              case neg =>
                have hir : i = (142598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142598
          case neg =>
            by_cases h : i.val < 142600
            case pos =>
              have hir : i = (142599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142599
            case neg =>
              by_cases h : i.val < 142601
              case pos =>
                have hir : i = (142600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142600
              case neg =>
                have hir : i = (142601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142601
      case neg =>
        by_cases h : i.val < 142608
        case pos =>
          by_cases h : i.val < 142605
          case pos =>
            by_cases h : i.val < 142603
            case pos =>
              have hir : i = (142602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142602
            case neg =>
              by_cases h : i.val < 142604
              case pos =>
                have hir : i = (142603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142603
              case neg =>
                have hir : i = (142604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142604
          case neg =>
            by_cases h : i.val < 142606
            case pos =>
              have hir : i = (142605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142605
            case neg =>
              by_cases h : i.val < 142607
              case pos =>
                have hir : i = (142606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142606
              case neg =>
                have hir : i = (142607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142607
        case neg =>
          by_cases h : i.val < 142611
          case pos =>
            by_cases h : i.val < 142609
            case pos =>
              have hir : i = (142608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142608
            case neg =>
              by_cases h : i.val < 142610
              case pos =>
                have hir : i = (142609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142609
              case neg =>
                have hir : i = (142610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142610
          case neg =>
            by_cases h : i.val < 142613
            case pos =>
              by_cases h : i.val < 142612
              case pos =>
                have hir : i = (142611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142611
              case neg =>
                have hir : i = (142612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142612
            case neg =>
              by_cases h : i.val < 142614
              case pos =>
                have hir : i = (142613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142613
              case neg =>
                have hir : i = (142614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142614
    case neg =>
      by_cases h : i.val < 142627
      case pos =>
        by_cases h : i.val < 142621
        case pos =>
          by_cases h : i.val < 142618
          case pos =>
            by_cases h : i.val < 142616
            case pos =>
              have hir : i = (142615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142615
            case neg =>
              by_cases h : i.val < 142617
              case pos =>
                have hir : i = (142616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142616
              case neg =>
                have hir : i = (142617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142617
          case neg =>
            by_cases h : i.val < 142619
            case pos =>
              have hir : i = (142618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142618
            case neg =>
              by_cases h : i.val < 142620
              case pos =>
                have hir : i = (142619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142619
              case neg =>
                have hir : i = (142620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142620
        case neg =>
          by_cases h : i.val < 142624
          case pos =>
            by_cases h : i.val < 142622
            case pos =>
              have hir : i = (142621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142621
            case neg =>
              by_cases h : i.val < 142623
              case pos =>
                have hir : i = (142622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142622
              case neg =>
                have hir : i = (142623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142623
          case neg =>
            by_cases h : i.val < 142625
            case pos =>
              have hir : i = (142624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142624
            case neg =>
              by_cases h : i.val < 142626
              case pos =>
                have hir : i = (142625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142625
              case neg =>
                have hir : i = (142626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142626
      case neg =>
        by_cases h : i.val < 142633
        case pos =>
          by_cases h : i.val < 142630
          case pos =>
            by_cases h : i.val < 142628
            case pos =>
              have hir : i = (142627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142627
            case neg =>
              by_cases h : i.val < 142629
              case pos =>
                have hir : i = (142628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142628
              case neg =>
                have hir : i = (142629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142629
          case neg =>
            by_cases h : i.val < 142631
            case pos =>
              have hir : i = (142630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142630
            case neg =>
              by_cases h : i.val < 142632
              case pos =>
                have hir : i = (142631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142631
              case neg =>
                have hir : i = (142632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142632
        case neg =>
          by_cases h : i.val < 142636
          case pos =>
            by_cases h : i.val < 142634
            case pos =>
              have hir : i = (142633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142633
            case neg =>
              by_cases h : i.val < 142635
              case pos =>
                have hir : i = (142634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142634
              case neg =>
                have hir : i = (142635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142635
          case neg =>
            by_cases h : i.val < 142638
            case pos =>
              by_cases h : i.val < 142637
              case pos =>
                have hir : i = (142636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142636
              case neg =>
                have hir : i = (142637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142637
            case neg =>
              by_cases h : i.val < 142639
              case pos =>
                have hir : i = (142638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142638
              case neg =>
                have hir : i = (142639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I089

end Elkies28.K28ScalarFactorization.Intervals
