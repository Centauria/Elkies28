import ScalarRows.H000
import ScalarRows.H001
import ScalarRows.H002
import ScalarRows.H003
import ScalarRows.H004
import ScalarRows.H005
import ScalarRows.H006
import ScalarRows.H007
import ScalarRows.H008
import ScalarRows.H009
import ScalarDyadic
import ScalarThreeFive
import Scalar48463
import K28SpecialRow17
import K28SpecialRow19

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [133640,133740). -/
theorem I000 (i : Fin 149155) (hlo : 133640 ≤ i.val) (hhi : i.val < 133740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 133690
  case pos =>
    by_cases h : i.val < 133665
    case pos =>
      by_cases h : i.val < 133652
      case pos =>
        by_cases h : i.val < 133646
        case pos =>
          by_cases h : i.val < 133643
          case pos =>
            by_cases h : i.val < 133641
            case pos =>
              have hir : i = (133640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Dyadic.ordinaryPi_A_row_133640
            case neg =>
              by_cases h : i.val < 133642
              case pos =>
                have hir : i = (133641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.SpecialThreeFive.ordinaryPi_A_row_133641
              case neg =>
                have hir : i = (133642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.SpecialThreeFive.ordinaryPi_A_row_133642
          case neg =>
            by_cases h : i.val < 133644
            case pos =>
              have hir : i = (133643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28SpecialRow17.ordinaryPi_A_row_133643
            case neg =>
              by_cases h : i.val < 133645
              case pos =>
                have hir : i = (133644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28SpecialRow19.ordinaryPi_A_row_133644
              case neg =>
                have hir : i = (133645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133645
        case neg =>
          by_cases h : i.val < 133649
          case pos =>
            by_cases h : i.val < 133647
            case pos =>
              have hir : i = (133646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133646
            case neg =>
              by_cases h : i.val < 133648
              case pos =>
                have hir : i = (133647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133647
              case neg =>
                have hir : i = (133648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133648
          case neg =>
            by_cases h : i.val < 133650
            case pos =>
              have hir : i = (133649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133649
            case neg =>
              by_cases h : i.val < 133651
              case pos =>
                have hir : i = (133650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133650
              case neg =>
                have hir : i = (133651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133651
      case neg =>
        by_cases h : i.val < 133658
        case pos =>
          by_cases h : i.val < 133655
          case pos =>
            by_cases h : i.val < 133653
            case pos =>
              have hir : i = (133652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133652
            case neg =>
              by_cases h : i.val < 133654
              case pos =>
                have hir : i = (133653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133653
              case neg =>
                have hir : i = (133654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133654
          case neg =>
            by_cases h : i.val < 133656
            case pos =>
              have hir : i = (133655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133655
            case neg =>
              by_cases h : i.val < 133657
              case pos =>
                have hir : i = (133656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133656
              case neg =>
                have hir : i = (133657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133657
        case neg =>
          by_cases h : i.val < 133661
          case pos =>
            by_cases h : i.val < 133659
            case pos =>
              have hir : i = (133658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133658
            case neg =>
              by_cases h : i.val < 133660
              case pos =>
                have hir : i = (133659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133659
              case neg =>
                have hir : i = (133660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133660
          case neg =>
            by_cases h : i.val < 133663
            case pos =>
              by_cases h : i.val < 133662
              case pos =>
                have hir : i = (133661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133661
              case neg =>
                have hir : i = (133662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133662
            case neg =>
              by_cases h : i.val < 133664
              case pos =>
                have hir : i = (133663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133663
              case neg =>
                have hir : i = (133664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133664
    case neg =>
      by_cases h : i.val < 133677
      case pos =>
        by_cases h : i.val < 133671
        case pos =>
          by_cases h : i.val < 133668
          case pos =>
            by_cases h : i.val < 133666
            case pos =>
              have hir : i = (133665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133665
            case neg =>
              by_cases h : i.val < 133667
              case pos =>
                have hir : i = (133666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133666
              case neg =>
                have hir : i = (133667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133667
          case neg =>
            by_cases h : i.val < 133669
            case pos =>
              have hir : i = (133668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133668
            case neg =>
              by_cases h : i.val < 133670
              case pos =>
                have hir : i = (133669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133669
              case neg =>
                have hir : i = (133670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133670
        case neg =>
          by_cases h : i.val < 133674
          case pos =>
            by_cases h : i.val < 133672
            case pos =>
              have hir : i = (133671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133671
            case neg =>
              by_cases h : i.val < 133673
              case pos =>
                have hir : i = (133672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133672
              case neg =>
                have hir : i = (133673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133673
          case neg =>
            by_cases h : i.val < 133675
            case pos =>
              have hir : i = (133674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133674
            case neg =>
              by_cases h : i.val < 133676
              case pos =>
                have hir : i = (133675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133675
              case neg =>
                have hir : i = (133676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133676
      case neg =>
        by_cases h : i.val < 133683
        case pos =>
          by_cases h : i.val < 133680
          case pos =>
            by_cases h : i.val < 133678
            case pos =>
              have hir : i = (133677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133677
            case neg =>
              by_cases h : i.val < 133679
              case pos =>
                have hir : i = (133678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133678
              case neg =>
                have hir : i = (133679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133679
          case neg =>
            by_cases h : i.val < 133681
            case pos =>
              have hir : i = (133680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133680
            case neg =>
              by_cases h : i.val < 133682
              case pos =>
                have hir : i = (133681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133681
              case neg =>
                have hir : i = (133682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133682
        case neg =>
          by_cases h : i.val < 133686
          case pos =>
            by_cases h : i.val < 133684
            case pos =>
              have hir : i = (133683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133683
            case neg =>
              by_cases h : i.val < 133685
              case pos =>
                have hir : i = (133684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133684
              case neg =>
                have hir : i = (133685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133685
          case neg =>
            by_cases h : i.val < 133688
            case pos =>
              by_cases h : i.val < 133687
              case pos =>
                have hir : i = (133686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133686
              case neg =>
                have hir : i = (133687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133687
            case neg =>
              by_cases h : i.val < 133689
              case pos =>
                have hir : i = (133688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133688
              case neg =>
                have hir : i = (133689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133689
  case neg =>
    by_cases h : i.val < 133715
    case pos =>
      by_cases h : i.val < 133702
      case pos =>
        by_cases h : i.val < 133696
        case pos =>
          by_cases h : i.val < 133693
          case pos =>
            by_cases h : i.val < 133691
            case pos =>
              have hir : i = (133690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133690
            case neg =>
              by_cases h : i.val < 133692
              case pos =>
                have hir : i = (133691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133691
              case neg =>
                have hir : i = (133692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133692
          case neg =>
            by_cases h : i.val < 133694
            case pos =>
              have hir : i = (133693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133693
            case neg =>
              by_cases h : i.val < 133695
              case pos =>
                have hir : i = (133694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133694
              case neg =>
                have hir : i = (133695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133695
        case neg =>
          by_cases h : i.val < 133699
          case pos =>
            by_cases h : i.val < 133697
            case pos =>
              have hir : i = (133696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133696
            case neg =>
              by_cases h : i.val < 133698
              case pos =>
                have hir : i = (133697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133697
              case neg =>
                have hir : i = (133698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133698
          case neg =>
            by_cases h : i.val < 133700
            case pos =>
              have hir : i = (133699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133699
            case neg =>
              by_cases h : i.val < 133701
              case pos =>
                have hir : i = (133700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133700
              case neg =>
                have hir : i = (133701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133701
      case neg =>
        by_cases h : i.val < 133708
        case pos =>
          by_cases h : i.val < 133705
          case pos =>
            by_cases h : i.val < 133703
            case pos =>
              have hir : i = (133702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133702
            case neg =>
              by_cases h : i.val < 133704
              case pos =>
                have hir : i = (133703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133703
              case neg =>
                have hir : i = (133704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133704
          case neg =>
            by_cases h : i.val < 133706
            case pos =>
              have hir : i = (133705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133705
            case neg =>
              by_cases h : i.val < 133707
              case pos =>
                have hir : i = (133706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133706
              case neg =>
                have hir : i = (133707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133707
        case neg =>
          by_cases h : i.val < 133711
          case pos =>
            by_cases h : i.val < 133709
            case pos =>
              have hir : i = (133708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133708
            case neg =>
              by_cases h : i.val < 133710
              case pos =>
                have hir : i = (133709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133709
              case neg =>
                have hir : i = (133710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133710
          case neg =>
            by_cases h : i.val < 133713
            case pos =>
              by_cases h : i.val < 133712
              case pos =>
                have hir : i = (133711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133711
              case neg =>
                have hir : i = (133712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133712
            case neg =>
              by_cases h : i.val < 133714
              case pos =>
                have hir : i = (133713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133713
              case neg =>
                have hir : i = (133714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133714
    case neg =>
      by_cases h : i.val < 133727
      case pos =>
        by_cases h : i.val < 133721
        case pos =>
          by_cases h : i.val < 133718
          case pos =>
            by_cases h : i.val < 133716
            case pos =>
              have hir : i = (133715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133715
            case neg =>
              by_cases h : i.val < 133717
              case pos =>
                have hir : i = (133716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133716
              case neg =>
                have hir : i = (133717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133717
          case neg =>
            by_cases h : i.val < 133719
            case pos =>
              have hir : i = (133718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133718
            case neg =>
              by_cases h : i.val < 133720
              case pos =>
                have hir : i = (133719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133719
              case neg =>
                have hir : i = (133720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133720
        case neg =>
          by_cases h : i.val < 133724
          case pos =>
            by_cases h : i.val < 133722
            case pos =>
              have hir : i = (133721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133721
            case neg =>
              by_cases h : i.val < 133723
              case pos =>
                have hir : i = (133722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133722
              case neg =>
                have hir : i = (133723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133723
          case neg =>
            by_cases h : i.val < 133725
            case pos =>
              have hir : i = (133724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133724
            case neg =>
              by_cases h : i.val < 133726
              case pos =>
                have hir : i = (133725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133725
              case neg =>
                have hir : i = (133726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133726
      case neg =>
        by_cases h : i.val < 133733
        case pos =>
          by_cases h : i.val < 133730
          case pos =>
            by_cases h : i.val < 133728
            case pos =>
              have hir : i = (133727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133727
            case neg =>
              by_cases h : i.val < 133729
              case pos =>
                have hir : i = (133728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133728
              case neg =>
                have hir : i = (133729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133729
          case neg =>
            by_cases h : i.val < 133731
            case pos =>
              have hir : i = (133730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133730
            case neg =>
              by_cases h : i.val < 133732
              case pos =>
                have hir : i = (133731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133731
              case neg =>
                have hir : i = (133732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133732
        case neg =>
          by_cases h : i.val < 133736
          case pos =>
            by_cases h : i.val < 133734
            case pos =>
              have hir : i = (133733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133733
            case neg =>
              by_cases h : i.val < 133735
              case pos =>
                have hir : i = (133734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133734
              case neg =>
                have hir : i = (133735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133735
          case neg =>
            by_cases h : i.val < 133738
            case pos =>
              by_cases h : i.val < 133737
              case pos =>
                have hir : i = (133736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133736
              case neg =>
                have hir : i = (133737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133737
            case neg =>
              by_cases h : i.val < 133739
              case pos =>
                have hir : i = (133738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133738
              case neg =>
                have hir : i = (133739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I000

/-- The complete scalar relation interval [133740,133840). -/
theorem I001 (i : Fin 149155) (hlo : 133740 ≤ i.val) (hhi : i.val < 133840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 133790
  case pos =>
    by_cases h : i.val < 133765
    case pos =>
      by_cases h : i.val < 133752
      case pos =>
        by_cases h : i.val < 133746
        case pos =>
          by_cases h : i.val < 133743
          case pos =>
            by_cases h : i.val < 133741
            case pos =>
              have hir : i = (133740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133740
            case neg =>
              by_cases h : i.val < 133742
              case pos =>
                have hir : i = (133741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133741
              case neg =>
                have hir : i = (133742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133742
          case neg =>
            by_cases h : i.val < 133744
            case pos =>
              have hir : i = (133743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133743
            case neg =>
              by_cases h : i.val < 133745
              case pos =>
                have hir : i = (133744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133744
              case neg =>
                have hir : i = (133745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133745
        case neg =>
          by_cases h : i.val < 133749
          case pos =>
            by_cases h : i.val < 133747
            case pos =>
              have hir : i = (133746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133746
            case neg =>
              by_cases h : i.val < 133748
              case pos =>
                have hir : i = (133747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133747
              case neg =>
                have hir : i = (133748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133748
          case neg =>
            by_cases h : i.val < 133750
            case pos =>
              have hir : i = (133749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133749
            case neg =>
              by_cases h : i.val < 133751
              case pos =>
                have hir : i = (133750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133750
              case neg =>
                have hir : i = (133751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133751
      case neg =>
        by_cases h : i.val < 133758
        case pos =>
          by_cases h : i.val < 133755
          case pos =>
            by_cases h : i.val < 133753
            case pos =>
              have hir : i = (133752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133752
            case neg =>
              by_cases h : i.val < 133754
              case pos =>
                have hir : i = (133753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133753
              case neg =>
                have hir : i = (133754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133754
          case neg =>
            by_cases h : i.val < 133756
            case pos =>
              have hir : i = (133755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133755
            case neg =>
              by_cases h : i.val < 133757
              case pos =>
                have hir : i = (133756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133756
              case neg =>
                have hir : i = (133757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133757
        case neg =>
          by_cases h : i.val < 133761
          case pos =>
            by_cases h : i.val < 133759
            case pos =>
              have hir : i = (133758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133758
            case neg =>
              by_cases h : i.val < 133760
              case pos =>
                have hir : i = (133759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133759
              case neg =>
                have hir : i = (133760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133760
          case neg =>
            by_cases h : i.val < 133763
            case pos =>
              by_cases h : i.val < 133762
              case pos =>
                have hir : i = (133761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133761
              case neg =>
                have hir : i = (133762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133762
            case neg =>
              by_cases h : i.val < 133764
              case pos =>
                have hir : i = (133763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133763
              case neg =>
                have hir : i = (133764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133764
    case neg =>
      by_cases h : i.val < 133777
      case pos =>
        by_cases h : i.val < 133771
        case pos =>
          by_cases h : i.val < 133768
          case pos =>
            by_cases h : i.val < 133766
            case pos =>
              have hir : i = (133765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133765
            case neg =>
              by_cases h : i.val < 133767
              case pos =>
                have hir : i = (133766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133766
              case neg =>
                have hir : i = (133767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133767
          case neg =>
            by_cases h : i.val < 133769
            case pos =>
              have hir : i = (133768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133768
            case neg =>
              by_cases h : i.val < 133770
              case pos =>
                have hir : i = (133769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133769
              case neg =>
                have hir : i = (133770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133770
        case neg =>
          by_cases h : i.val < 133774
          case pos =>
            by_cases h : i.val < 133772
            case pos =>
              have hir : i = (133771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133771
            case neg =>
              by_cases h : i.val < 133773
              case pos =>
                have hir : i = (133772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133772
              case neg =>
                have hir : i = (133773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133773
          case neg =>
            by_cases h : i.val < 133775
            case pos =>
              have hir : i = (133774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133774
            case neg =>
              by_cases h : i.val < 133776
              case pos =>
                have hir : i = (133775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133775
              case neg =>
                have hir : i = (133776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133776
      case neg =>
        by_cases h : i.val < 133783
        case pos =>
          by_cases h : i.val < 133780
          case pos =>
            by_cases h : i.val < 133778
            case pos =>
              have hir : i = (133777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133777
            case neg =>
              by_cases h : i.val < 133779
              case pos =>
                have hir : i = (133778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133778
              case neg =>
                have hir : i = (133779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133779
          case neg =>
            by_cases h : i.val < 133781
            case pos =>
              have hir : i = (133780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133780
            case neg =>
              by_cases h : i.val < 133782
              case pos =>
                have hir : i = (133781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133781
              case neg =>
                have hir : i = (133782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133782
        case neg =>
          by_cases h : i.val < 133786
          case pos =>
            by_cases h : i.val < 133784
            case pos =>
              have hir : i = (133783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133783
            case neg =>
              by_cases h : i.val < 133785
              case pos =>
                have hir : i = (133784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133784
              case neg =>
                have hir : i = (133785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133785
          case neg =>
            by_cases h : i.val < 133788
            case pos =>
              by_cases h : i.val < 133787
              case pos =>
                have hir : i = (133786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133786
              case neg =>
                have hir : i = (133787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133787
            case neg =>
              by_cases h : i.val < 133789
              case pos =>
                have hir : i = (133788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133788
              case neg =>
                have hir : i = (133789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133789
  case neg =>
    by_cases h : i.val < 133815
    case pos =>
      by_cases h : i.val < 133802
      case pos =>
        by_cases h : i.val < 133796
        case pos =>
          by_cases h : i.val < 133793
          case pos =>
            by_cases h : i.val < 133791
            case pos =>
              have hir : i = (133790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133790
            case neg =>
              by_cases h : i.val < 133792
              case pos =>
                have hir : i = (133791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133791
              case neg =>
                have hir : i = (133792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133792
          case neg =>
            by_cases h : i.val < 133794
            case pos =>
              have hir : i = (133793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133793
            case neg =>
              by_cases h : i.val < 133795
              case pos =>
                have hir : i = (133794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133794
              case neg =>
                have hir : i = (133795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133795
        case neg =>
          by_cases h : i.val < 133799
          case pos =>
            by_cases h : i.val < 133797
            case pos =>
              have hir : i = (133796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133796
            case neg =>
              by_cases h : i.val < 133798
              case pos =>
                have hir : i = (133797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133797
              case neg =>
                have hir : i = (133798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133798
          case neg =>
            by_cases h : i.val < 133800
            case pos =>
              have hir : i = (133799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133799
            case neg =>
              by_cases h : i.val < 133801
              case pos =>
                have hir : i = (133800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133800
              case neg =>
                have hir : i = (133801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133801
      case neg =>
        by_cases h : i.val < 133808
        case pos =>
          by_cases h : i.val < 133805
          case pos =>
            by_cases h : i.val < 133803
            case pos =>
              have hir : i = (133802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133802
            case neg =>
              by_cases h : i.val < 133804
              case pos =>
                have hir : i = (133803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133803
              case neg =>
                have hir : i = (133804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133804
          case neg =>
            by_cases h : i.val < 133806
            case pos =>
              have hir : i = (133805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133805
            case neg =>
              by_cases h : i.val < 133807
              case pos =>
                have hir : i = (133806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133806
              case neg =>
                have hir : i = (133807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133807
        case neg =>
          by_cases h : i.val < 133811
          case pos =>
            by_cases h : i.val < 133809
            case pos =>
              have hir : i = (133808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133808
            case neg =>
              by_cases h : i.val < 133810
              case pos =>
                have hir : i = (133809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133809
              case neg =>
                have hir : i = (133810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133810
          case neg =>
            by_cases h : i.val < 133813
            case pos =>
              by_cases h : i.val < 133812
              case pos =>
                have hir : i = (133811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133811
              case neg =>
                have hir : i = (133812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133812
            case neg =>
              by_cases h : i.val < 133814
              case pos =>
                have hir : i = (133813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133813
              case neg =>
                have hir : i = (133814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133814
    case neg =>
      by_cases h : i.val < 133827
      case pos =>
        by_cases h : i.val < 133821
        case pos =>
          by_cases h : i.val < 133818
          case pos =>
            by_cases h : i.val < 133816
            case pos =>
              have hir : i = (133815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133815
            case neg =>
              by_cases h : i.val < 133817
              case pos =>
                have hir : i = (133816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133816
              case neg =>
                have hir : i = (133817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133817
          case neg =>
            by_cases h : i.val < 133819
            case pos =>
              have hir : i = (133818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133818
            case neg =>
              by_cases h : i.val < 133820
              case pos =>
                have hir : i = (133819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133819
              case neg =>
                have hir : i = (133820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133820
        case neg =>
          by_cases h : i.val < 133824
          case pos =>
            by_cases h : i.val < 133822
            case pos =>
              have hir : i = (133821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133821
            case neg =>
              by_cases h : i.val < 133823
              case pos =>
                have hir : i = (133822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133822
              case neg =>
                have hir : i = (133823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133823
          case neg =>
            by_cases h : i.val < 133825
            case pos =>
              have hir : i = (133824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133824
            case neg =>
              by_cases h : i.val < 133826
              case pos =>
                have hir : i = (133825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133825
              case neg =>
                have hir : i = (133826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133826
      case neg =>
        by_cases h : i.val < 133833
        case pos =>
          by_cases h : i.val < 133830
          case pos =>
            by_cases h : i.val < 133828
            case pos =>
              have hir : i = (133827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133827
            case neg =>
              by_cases h : i.val < 133829
              case pos =>
                have hir : i = (133828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133828
              case neg =>
                have hir : i = (133829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133829
          case neg =>
            by_cases h : i.val < 133831
            case pos =>
              have hir : i = (133830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133830
            case neg =>
              by_cases h : i.val < 133832
              case pos =>
                have hir : i = (133831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133831
              case neg =>
                have hir : i = (133832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133832
        case neg =>
          by_cases h : i.val < 133836
          case pos =>
            by_cases h : i.val < 133834
            case pos =>
              have hir : i = (133833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133833
            case neg =>
              by_cases h : i.val < 133835
              case pos =>
                have hir : i = (133834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133834
              case neg =>
                have hir : i = (133835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133835
          case neg =>
            by_cases h : i.val < 133838
            case pos =>
              by_cases h : i.val < 133837
              case pos =>
                have hir : i = (133836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133836
              case neg =>
                have hir : i = (133837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133837
            case neg =>
              by_cases h : i.val < 133839
              case pos =>
                have hir : i = (133838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133838
              case neg =>
                have hir : i = (133839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I001

/-- The complete scalar relation interval [133840,133940). -/
theorem I002 (i : Fin 149155) (hlo : 133840 ≤ i.val) (hhi : i.val < 133940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 133890
  case pos =>
    by_cases h : i.val < 133865
    case pos =>
      by_cases h : i.val < 133852
      case pos =>
        by_cases h : i.val < 133846
        case pos =>
          by_cases h : i.val < 133843
          case pos =>
            by_cases h : i.val < 133841
            case pos =>
              have hir : i = (133840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133840
            case neg =>
              by_cases h : i.val < 133842
              case pos =>
                have hir : i = (133841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133841
              case neg =>
                have hir : i = (133842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133842
          case neg =>
            by_cases h : i.val < 133844
            case pos =>
              have hir : i = (133843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133843
            case neg =>
              by_cases h : i.val < 133845
              case pos =>
                have hir : i = (133844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133844
              case neg =>
                have hir : i = (133845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133845
        case neg =>
          by_cases h : i.val < 133849
          case pos =>
            by_cases h : i.val < 133847
            case pos =>
              have hir : i = (133846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133846
            case neg =>
              by_cases h : i.val < 133848
              case pos =>
                have hir : i = (133847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133847
              case neg =>
                have hir : i = (133848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133848
          case neg =>
            by_cases h : i.val < 133850
            case pos =>
              have hir : i = (133849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133849
            case neg =>
              by_cases h : i.val < 133851
              case pos =>
                have hir : i = (133850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133850
              case neg =>
                have hir : i = (133851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133851
      case neg =>
        by_cases h : i.val < 133858
        case pos =>
          by_cases h : i.val < 133855
          case pos =>
            by_cases h : i.val < 133853
            case pos =>
              have hir : i = (133852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133852
            case neg =>
              by_cases h : i.val < 133854
              case pos =>
                have hir : i = (133853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133853
              case neg =>
                have hir : i = (133854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133854
          case neg =>
            by_cases h : i.val < 133856
            case pos =>
              have hir : i = (133855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133855
            case neg =>
              by_cases h : i.val < 133857
              case pos =>
                have hir : i = (133856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133856
              case neg =>
                have hir : i = (133857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133857
        case neg =>
          by_cases h : i.val < 133861
          case pos =>
            by_cases h : i.val < 133859
            case pos =>
              have hir : i = (133858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133858
            case neg =>
              by_cases h : i.val < 133860
              case pos =>
                have hir : i = (133859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133859
              case neg =>
                have hir : i = (133860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133860
          case neg =>
            by_cases h : i.val < 133863
            case pos =>
              by_cases h : i.val < 133862
              case pos =>
                have hir : i = (133861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133861
              case neg =>
                have hir : i = (133862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133862
            case neg =>
              by_cases h : i.val < 133864
              case pos =>
                have hir : i = (133863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133863
              case neg =>
                have hir : i = (133864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133864
    case neg =>
      by_cases h : i.val < 133877
      case pos =>
        by_cases h : i.val < 133871
        case pos =>
          by_cases h : i.val < 133868
          case pos =>
            by_cases h : i.val < 133866
            case pos =>
              have hir : i = (133865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133865
            case neg =>
              by_cases h : i.val < 133867
              case pos =>
                have hir : i = (133866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133866
              case neg =>
                have hir : i = (133867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133867
          case neg =>
            by_cases h : i.val < 133869
            case pos =>
              have hir : i = (133868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133868
            case neg =>
              by_cases h : i.val < 133870
              case pos =>
                have hir : i = (133869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133869
              case neg =>
                have hir : i = (133870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133870
        case neg =>
          by_cases h : i.val < 133874
          case pos =>
            by_cases h : i.val < 133872
            case pos =>
              have hir : i = (133871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133871
            case neg =>
              by_cases h : i.val < 133873
              case pos =>
                have hir : i = (133872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133872
              case neg =>
                have hir : i = (133873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133873
          case neg =>
            by_cases h : i.val < 133875
            case pos =>
              have hir : i = (133874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133874
            case neg =>
              by_cases h : i.val < 133876
              case pos =>
                have hir : i = (133875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133875
              case neg =>
                have hir : i = (133876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133876
      case neg =>
        by_cases h : i.val < 133883
        case pos =>
          by_cases h : i.val < 133880
          case pos =>
            by_cases h : i.val < 133878
            case pos =>
              have hir : i = (133877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133877
            case neg =>
              by_cases h : i.val < 133879
              case pos =>
                have hir : i = (133878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133878
              case neg =>
                have hir : i = (133879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133879
          case neg =>
            by_cases h : i.val < 133881
            case pos =>
              have hir : i = (133880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133880
            case neg =>
              by_cases h : i.val < 133882
              case pos =>
                have hir : i = (133881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133881
              case neg =>
                have hir : i = (133882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133882
        case neg =>
          by_cases h : i.val < 133886
          case pos =>
            by_cases h : i.val < 133884
            case pos =>
              have hir : i = (133883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133883
            case neg =>
              by_cases h : i.val < 133885
              case pos =>
                have hir : i = (133884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133884
              case neg =>
                have hir : i = (133885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133885
          case neg =>
            by_cases h : i.val < 133888
            case pos =>
              by_cases h : i.val < 133887
              case pos =>
                have hir : i = (133886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133886
              case neg =>
                have hir : i = (133887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133887
            case neg =>
              by_cases h : i.val < 133889
              case pos =>
                have hir : i = (133888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133888
              case neg =>
                have hir : i = (133889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133889
  case neg =>
    by_cases h : i.val < 133915
    case pos =>
      by_cases h : i.val < 133902
      case pos =>
        by_cases h : i.val < 133896
        case pos =>
          by_cases h : i.val < 133893
          case pos =>
            by_cases h : i.val < 133891
            case pos =>
              have hir : i = (133890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133890
            case neg =>
              by_cases h : i.val < 133892
              case pos =>
                have hir : i = (133891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133891
              case neg =>
                have hir : i = (133892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133892
          case neg =>
            by_cases h : i.val < 133894
            case pos =>
              have hir : i = (133893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133893
            case neg =>
              by_cases h : i.val < 133895
              case pos =>
                have hir : i = (133894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133894
              case neg =>
                have hir : i = (133895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133895
        case neg =>
          by_cases h : i.val < 133899
          case pos =>
            by_cases h : i.val < 133897
            case pos =>
              have hir : i = (133896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133896
            case neg =>
              by_cases h : i.val < 133898
              case pos =>
                have hir : i = (133897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133897
              case neg =>
                have hir : i = (133898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133898
          case neg =>
            by_cases h : i.val < 133900
            case pos =>
              have hir : i = (133899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133899
            case neg =>
              by_cases h : i.val < 133901
              case pos =>
                have hir : i = (133900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133900
              case neg =>
                have hir : i = (133901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133901
      case neg =>
        by_cases h : i.val < 133908
        case pos =>
          by_cases h : i.val < 133905
          case pos =>
            by_cases h : i.val < 133903
            case pos =>
              have hir : i = (133902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133902
            case neg =>
              by_cases h : i.val < 133904
              case pos =>
                have hir : i = (133903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133903
              case neg =>
                have hir : i = (133904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133904
          case neg =>
            by_cases h : i.val < 133906
            case pos =>
              have hir : i = (133905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133905
            case neg =>
              by_cases h : i.val < 133907
              case pos =>
                have hir : i = (133906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133906
              case neg =>
                have hir : i = (133907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133907
        case neg =>
          by_cases h : i.val < 133911
          case pos =>
            by_cases h : i.val < 133909
            case pos =>
              have hir : i = (133908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133908
            case neg =>
              by_cases h : i.val < 133910
              case pos =>
                have hir : i = (133909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133909
              case neg =>
                have hir : i = (133910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133910
          case neg =>
            by_cases h : i.val < 133913
            case pos =>
              by_cases h : i.val < 133912
              case pos =>
                have hir : i = (133911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133911
              case neg =>
                have hir : i = (133912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133912
            case neg =>
              by_cases h : i.val < 133914
              case pos =>
                have hir : i = (133913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133913
              case neg =>
                have hir : i = (133914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133914
    case neg =>
      by_cases h : i.val < 133927
      case pos =>
        by_cases h : i.val < 133921
        case pos =>
          by_cases h : i.val < 133918
          case pos =>
            by_cases h : i.val < 133916
            case pos =>
              have hir : i = (133915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133915
            case neg =>
              by_cases h : i.val < 133917
              case pos =>
                have hir : i = (133916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133916
              case neg =>
                have hir : i = (133917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133917
          case neg =>
            by_cases h : i.val < 133919
            case pos =>
              have hir : i = (133918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133918
            case neg =>
              by_cases h : i.val < 133920
              case pos =>
                have hir : i = (133919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133919
              case neg =>
                have hir : i = (133920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133920
        case neg =>
          by_cases h : i.val < 133924
          case pos =>
            by_cases h : i.val < 133922
            case pos =>
              have hir : i = (133921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133921
            case neg =>
              by_cases h : i.val < 133923
              case pos =>
                have hir : i = (133922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133922
              case neg =>
                have hir : i = (133923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133923
          case neg =>
            by_cases h : i.val < 133925
            case pos =>
              have hir : i = (133924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133924
            case neg =>
              by_cases h : i.val < 133926
              case pos =>
                have hir : i = (133925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133925
              case neg =>
                have hir : i = (133926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133926
      case neg =>
        by_cases h : i.val < 133933
        case pos =>
          by_cases h : i.val < 133930
          case pos =>
            by_cases h : i.val < 133928
            case pos =>
              have hir : i = (133927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133927
            case neg =>
              by_cases h : i.val < 133929
              case pos =>
                have hir : i = (133928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133928
              case neg =>
                have hir : i = (133929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133929
          case neg =>
            by_cases h : i.val < 133931
            case pos =>
              have hir : i = (133930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133930
            case neg =>
              by_cases h : i.val < 133932
              case pos =>
                have hir : i = (133931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133931
              case neg =>
                have hir : i = (133932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133932
        case neg =>
          by_cases h : i.val < 133936
          case pos =>
            by_cases h : i.val < 133934
            case pos =>
              have hir : i = (133933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133933
            case neg =>
              by_cases h : i.val < 133935
              case pos =>
                have hir : i = (133934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133934
              case neg =>
                have hir : i = (133935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133935
          case neg =>
            by_cases h : i.val < 133938
            case pos =>
              by_cases h : i.val < 133937
              case pos =>
                have hir : i = (133936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133936
              case neg =>
                have hir : i = (133937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133937
            case neg =>
              by_cases h : i.val < 133939
              case pos =>
                have hir : i = (133938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133938
              case neg =>
                have hir : i = (133939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I002

/-- The complete scalar relation interval [133940,134040). -/
theorem I003 (i : Fin 149155) (hlo : 133940 ≤ i.val) (hhi : i.val < 134040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 133990
  case pos =>
    by_cases h : i.val < 133965
    case pos =>
      by_cases h : i.val < 133952
      case pos =>
        by_cases h : i.val < 133946
        case pos =>
          by_cases h : i.val < 133943
          case pos =>
            by_cases h : i.val < 133941
            case pos =>
              have hir : i = (133940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133940
            case neg =>
              by_cases h : i.val < 133942
              case pos =>
                have hir : i = (133941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133941
              case neg =>
                have hir : i = (133942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133942
          case neg =>
            by_cases h : i.val < 133944
            case pos =>
              have hir : i = (133943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133943
            case neg =>
              by_cases h : i.val < 133945
              case pos =>
                have hir : i = (133944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133944
              case neg =>
                have hir : i = (133945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133945
        case neg =>
          by_cases h : i.val < 133949
          case pos =>
            by_cases h : i.val < 133947
            case pos =>
              have hir : i = (133946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133946
            case neg =>
              by_cases h : i.val < 133948
              case pos =>
                have hir : i = (133947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133947
              case neg =>
                have hir : i = (133948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133948
          case neg =>
            by_cases h : i.val < 133950
            case pos =>
              have hir : i = (133949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133949
            case neg =>
              by_cases h : i.val < 133951
              case pos =>
                have hir : i = (133950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133950
              case neg =>
                have hir : i = (133951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133951
      case neg =>
        by_cases h : i.val < 133958
        case pos =>
          by_cases h : i.val < 133955
          case pos =>
            by_cases h : i.val < 133953
            case pos =>
              have hir : i = (133952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133952
            case neg =>
              by_cases h : i.val < 133954
              case pos =>
                have hir : i = (133953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133953
              case neg =>
                have hir : i = (133954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133954
          case neg =>
            by_cases h : i.val < 133956
            case pos =>
              have hir : i = (133955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133955
            case neg =>
              by_cases h : i.val < 133957
              case pos =>
                have hir : i = (133956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133956
              case neg =>
                have hir : i = (133957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133957
        case neg =>
          by_cases h : i.val < 133961
          case pos =>
            by_cases h : i.val < 133959
            case pos =>
              have hir : i = (133958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133958
            case neg =>
              by_cases h : i.val < 133960
              case pos =>
                have hir : i = (133959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133959
              case neg =>
                have hir : i = (133960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133960
          case neg =>
            by_cases h : i.val < 133963
            case pos =>
              by_cases h : i.val < 133962
              case pos =>
                have hir : i = (133961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133961
              case neg =>
                have hir : i = (133962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133962
            case neg =>
              by_cases h : i.val < 133964
              case pos =>
                have hir : i = (133963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133963
              case neg =>
                have hir : i = (133964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133964
    case neg =>
      by_cases h : i.val < 133977
      case pos =>
        by_cases h : i.val < 133971
        case pos =>
          by_cases h : i.val < 133968
          case pos =>
            by_cases h : i.val < 133966
            case pos =>
              have hir : i = (133965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133965
            case neg =>
              by_cases h : i.val < 133967
              case pos =>
                have hir : i = (133966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133966
              case neg =>
                have hir : i = (133967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133967
          case neg =>
            by_cases h : i.val < 133969
            case pos =>
              have hir : i = (133968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133968
            case neg =>
              by_cases h : i.val < 133970
              case pos =>
                have hir : i = (133969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133969
              case neg =>
                have hir : i = (133970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133970
        case neg =>
          by_cases h : i.val < 133974
          case pos =>
            by_cases h : i.val < 133972
            case pos =>
              have hir : i = (133971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133971
            case neg =>
              by_cases h : i.val < 133973
              case pos =>
                have hir : i = (133972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133972
              case neg =>
                have hir : i = (133973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133973
          case neg =>
            by_cases h : i.val < 133975
            case pos =>
              have hir : i = (133974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133974
            case neg =>
              by_cases h : i.val < 133976
              case pos =>
                have hir : i = (133975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133975
              case neg =>
                have hir : i = (133976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133976
      case neg =>
        by_cases h : i.val < 133983
        case pos =>
          by_cases h : i.val < 133980
          case pos =>
            by_cases h : i.val < 133978
            case pos =>
              have hir : i = (133977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133977
            case neg =>
              by_cases h : i.val < 133979
              case pos =>
                have hir : i = (133978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133978
              case neg =>
                have hir : i = (133979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133979
          case neg =>
            by_cases h : i.val < 133981
            case pos =>
              have hir : i = (133980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133980
            case neg =>
              by_cases h : i.val < 133982
              case pos =>
                have hir : i = (133981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133981
              case neg =>
                have hir : i = (133982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133982
        case neg =>
          by_cases h : i.val < 133986
          case pos =>
            by_cases h : i.val < 133984
            case pos =>
              have hir : i = (133983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133983
            case neg =>
              by_cases h : i.val < 133985
              case pos =>
                have hir : i = (133984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133984
              case neg =>
                have hir : i = (133985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133985
          case neg =>
            by_cases h : i.val < 133988
            case pos =>
              by_cases h : i.val < 133987
              case pos =>
                have hir : i = (133986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133986
              case neg =>
                have hir : i = (133987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133987
            case neg =>
              by_cases h : i.val < 133989
              case pos =>
                have hir : i = (133988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133988
              case neg =>
                have hir : i = (133989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133989
  case neg =>
    by_cases h : i.val < 134015
    case pos =>
      by_cases h : i.val < 134002
      case pos =>
        by_cases h : i.val < 133996
        case pos =>
          by_cases h : i.val < 133993
          case pos =>
            by_cases h : i.val < 133991
            case pos =>
              have hir : i = (133990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133990
            case neg =>
              by_cases h : i.val < 133992
              case pos =>
                have hir : i = (133991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133991
              case neg =>
                have hir : i = (133992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133992
          case neg =>
            by_cases h : i.val < 133994
            case pos =>
              have hir : i = (133993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133993
            case neg =>
              by_cases h : i.val < 133995
              case pos =>
                have hir : i = (133994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133994
              case neg =>
                have hir : i = (133995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133995
        case neg =>
          by_cases h : i.val < 133999
          case pos =>
            by_cases h : i.val < 133997
            case pos =>
              have hir : i = (133996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133996
            case neg =>
              by_cases h : i.val < 133998
              case pos =>
                have hir : i = (133997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133997
              case neg =>
                have hir : i = (133998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_133998
          case neg =>
            by_cases h : i.val < 134000
            case pos =>
              have hir : i = (133999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_133999
            case neg =>
              by_cases h : i.val < 134001
              case pos =>
                have hir : i = (134000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134000
              case neg =>
                have hir : i = (134001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134001
      case neg =>
        by_cases h : i.val < 134008
        case pos =>
          by_cases h : i.val < 134005
          case pos =>
            by_cases h : i.val < 134003
            case pos =>
              have hir : i = (134002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134002
            case neg =>
              by_cases h : i.val < 134004
              case pos =>
                have hir : i = (134003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134003
              case neg =>
                have hir : i = (134004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134004
          case neg =>
            by_cases h : i.val < 134006
            case pos =>
              have hir : i = (134005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134005
            case neg =>
              by_cases h : i.val < 134007
              case pos =>
                have hir : i = (134006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134006
              case neg =>
                have hir : i = (134007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134007
        case neg =>
          by_cases h : i.val < 134011
          case pos =>
            by_cases h : i.val < 134009
            case pos =>
              have hir : i = (134008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134008
            case neg =>
              by_cases h : i.val < 134010
              case pos =>
                have hir : i = (134009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134009
              case neg =>
                have hir : i = (134010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134010
          case neg =>
            by_cases h : i.val < 134013
            case pos =>
              by_cases h : i.val < 134012
              case pos =>
                have hir : i = (134011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134011
              case neg =>
                have hir : i = (134012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134012
            case neg =>
              by_cases h : i.val < 134014
              case pos =>
                have hir : i = (134013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134013
              case neg =>
                have hir : i = (134014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134014
    case neg =>
      by_cases h : i.val < 134027
      case pos =>
        by_cases h : i.val < 134021
        case pos =>
          by_cases h : i.val < 134018
          case pos =>
            by_cases h : i.val < 134016
            case pos =>
              have hir : i = (134015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134015
            case neg =>
              by_cases h : i.val < 134017
              case pos =>
                have hir : i = (134016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134016
              case neg =>
                have hir : i = (134017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134017
          case neg =>
            by_cases h : i.val < 134019
            case pos =>
              have hir : i = (134018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134018
            case neg =>
              by_cases h : i.val < 134020
              case pos =>
                have hir : i = (134019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134019
              case neg =>
                have hir : i = (134020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134020
        case neg =>
          by_cases h : i.val < 134024
          case pos =>
            by_cases h : i.val < 134022
            case pos =>
              have hir : i = (134021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134021
            case neg =>
              by_cases h : i.val < 134023
              case pos =>
                have hir : i = (134022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134022
              case neg =>
                have hir : i = (134023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134023
          case neg =>
            by_cases h : i.val < 134025
            case pos =>
              have hir : i = (134024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134024
            case neg =>
              by_cases h : i.val < 134026
              case pos =>
                have hir : i = (134025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134025
              case neg =>
                have hir : i = (134026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134026
      case neg =>
        by_cases h : i.val < 134033
        case pos =>
          by_cases h : i.val < 134030
          case pos =>
            by_cases h : i.val < 134028
            case pos =>
              have hir : i = (134027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134027
            case neg =>
              by_cases h : i.val < 134029
              case pos =>
                have hir : i = (134028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134028
              case neg =>
                have hir : i = (134029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134029
          case neg =>
            by_cases h : i.val < 134031
            case pos =>
              have hir : i = (134030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134030
            case neg =>
              by_cases h : i.val < 134032
              case pos =>
                have hir : i = (134031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134031
              case neg =>
                have hir : i = (134032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134032
        case neg =>
          by_cases h : i.val < 134036
          case pos =>
            by_cases h : i.val < 134034
            case pos =>
              have hir : i = (134033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134033
            case neg =>
              by_cases h : i.val < 134035
              case pos =>
                have hir : i = (134034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134034
              case neg =>
                have hir : i = (134035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134035
          case neg =>
            by_cases h : i.val < 134038
            case pos =>
              by_cases h : i.val < 134037
              case pos =>
                have hir : i = (134036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134036
              case neg =>
                have hir : i = (134037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134037
            case neg =>
              by_cases h : i.val < 134039
              case pos =>
                have hir : i = (134038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134038
              case neg =>
                have hir : i = (134039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I003

/-- The complete scalar relation interval [134040,134140). -/
theorem I004 (i : Fin 149155) (hlo : 134040 ≤ i.val) (hhi : i.val < 134140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 134090
  case pos =>
    by_cases h : i.val < 134065
    case pos =>
      by_cases h : i.val < 134052
      case pos =>
        by_cases h : i.val < 134046
        case pos =>
          by_cases h : i.val < 134043
          case pos =>
            by_cases h : i.val < 134041
            case pos =>
              have hir : i = (134040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134040
            case neg =>
              by_cases h : i.val < 134042
              case pos =>
                have hir : i = (134041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134041
              case neg =>
                have hir : i = (134042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134042
          case neg =>
            by_cases h : i.val < 134044
            case pos =>
              have hir : i = (134043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134043
            case neg =>
              by_cases h : i.val < 134045
              case pos =>
                have hir : i = (134044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134044
              case neg =>
                have hir : i = (134045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134045
        case neg =>
          by_cases h : i.val < 134049
          case pos =>
            by_cases h : i.val < 134047
            case pos =>
              have hir : i = (134046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134046
            case neg =>
              by_cases h : i.val < 134048
              case pos =>
                have hir : i = (134047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134047
              case neg =>
                have hir : i = (134048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134048
          case neg =>
            by_cases h : i.val < 134050
            case pos =>
              have hir : i = (134049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134049
            case neg =>
              by_cases h : i.val < 134051
              case pos =>
                have hir : i = (134050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134050
              case neg =>
                have hir : i = (134051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134051
      case neg =>
        by_cases h : i.val < 134058
        case pos =>
          by_cases h : i.val < 134055
          case pos =>
            by_cases h : i.val < 134053
            case pos =>
              have hir : i = (134052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134052
            case neg =>
              by_cases h : i.val < 134054
              case pos =>
                have hir : i = (134053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134053
              case neg =>
                have hir : i = (134054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134054
          case neg =>
            by_cases h : i.val < 134056
            case pos =>
              have hir : i = (134055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134055
            case neg =>
              by_cases h : i.val < 134057
              case pos =>
                have hir : i = (134056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134056
              case neg =>
                have hir : i = (134057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134057
        case neg =>
          by_cases h : i.val < 134061
          case pos =>
            by_cases h : i.val < 134059
            case pos =>
              have hir : i = (134058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134058
            case neg =>
              by_cases h : i.val < 134060
              case pos =>
                have hir : i = (134059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134059
              case neg =>
                have hir : i = (134060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134060
          case neg =>
            by_cases h : i.val < 134063
            case pos =>
              by_cases h : i.val < 134062
              case pos =>
                have hir : i = (134061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134061
              case neg =>
                have hir : i = (134062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134062
            case neg =>
              by_cases h : i.val < 134064
              case pos =>
                have hir : i = (134063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134063
              case neg =>
                have hir : i = (134064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134064
    case neg =>
      by_cases h : i.val < 134077
      case pos =>
        by_cases h : i.val < 134071
        case pos =>
          by_cases h : i.val < 134068
          case pos =>
            by_cases h : i.val < 134066
            case pos =>
              have hir : i = (134065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134065
            case neg =>
              by_cases h : i.val < 134067
              case pos =>
                have hir : i = (134066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134066
              case neg =>
                have hir : i = (134067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134067
          case neg =>
            by_cases h : i.val < 134069
            case pos =>
              have hir : i = (134068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134068
            case neg =>
              by_cases h : i.val < 134070
              case pos =>
                have hir : i = (134069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134069
              case neg =>
                have hir : i = (134070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134070
        case neg =>
          by_cases h : i.val < 134074
          case pos =>
            by_cases h : i.val < 134072
            case pos =>
              have hir : i = (134071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134071
            case neg =>
              by_cases h : i.val < 134073
              case pos =>
                have hir : i = (134072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134072
              case neg =>
                have hir : i = (134073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134073
          case neg =>
            by_cases h : i.val < 134075
            case pos =>
              have hir : i = (134074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134074
            case neg =>
              by_cases h : i.val < 134076
              case pos =>
                have hir : i = (134075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134075
              case neg =>
                have hir : i = (134076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134076
      case neg =>
        by_cases h : i.val < 134083
        case pos =>
          by_cases h : i.val < 134080
          case pos =>
            by_cases h : i.val < 134078
            case pos =>
              have hir : i = (134077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134077
            case neg =>
              by_cases h : i.val < 134079
              case pos =>
                have hir : i = (134078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134078
              case neg =>
                have hir : i = (134079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134079
          case neg =>
            by_cases h : i.val < 134081
            case pos =>
              have hir : i = (134080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134080
            case neg =>
              by_cases h : i.val < 134082
              case pos =>
                have hir : i = (134081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134081
              case neg =>
                have hir : i = (134082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134082
        case neg =>
          by_cases h : i.val < 134086
          case pos =>
            by_cases h : i.val < 134084
            case pos =>
              have hir : i = (134083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134083
            case neg =>
              by_cases h : i.val < 134085
              case pos =>
                have hir : i = (134084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134084
              case neg =>
                have hir : i = (134085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134085
          case neg =>
            by_cases h : i.val < 134088
            case pos =>
              by_cases h : i.val < 134087
              case pos =>
                have hir : i = (134086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134086
              case neg =>
                have hir : i = (134087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134087
            case neg =>
              by_cases h : i.val < 134089
              case pos =>
                have hir : i = (134088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134088
              case neg =>
                have hir : i = (134089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134089
  case neg =>
    by_cases h : i.val < 134115
    case pos =>
      by_cases h : i.val < 134102
      case pos =>
        by_cases h : i.val < 134096
        case pos =>
          by_cases h : i.val < 134093
          case pos =>
            by_cases h : i.val < 134091
            case pos =>
              have hir : i = (134090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134090
            case neg =>
              by_cases h : i.val < 134092
              case pos =>
                have hir : i = (134091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134091
              case neg =>
                have hir : i = (134092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134092
          case neg =>
            by_cases h : i.val < 134094
            case pos =>
              have hir : i = (134093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134093
            case neg =>
              by_cases h : i.val < 134095
              case pos =>
                have hir : i = (134094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134094
              case neg =>
                have hir : i = (134095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134095
        case neg =>
          by_cases h : i.val < 134099
          case pos =>
            by_cases h : i.val < 134097
            case pos =>
              have hir : i = (134096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134096
            case neg =>
              by_cases h : i.val < 134098
              case pos =>
                have hir : i = (134097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134097
              case neg =>
                have hir : i = (134098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134098
          case neg =>
            by_cases h : i.val < 134100
            case pos =>
              have hir : i = (134099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134099
            case neg =>
              by_cases h : i.val < 134101
              case pos =>
                have hir : i = (134100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134100
              case neg =>
                have hir : i = (134101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134101
      case neg =>
        by_cases h : i.val < 134108
        case pos =>
          by_cases h : i.val < 134105
          case pos =>
            by_cases h : i.val < 134103
            case pos =>
              have hir : i = (134102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134102
            case neg =>
              by_cases h : i.val < 134104
              case pos =>
                have hir : i = (134103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134103
              case neg =>
                have hir : i = (134104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134104
          case neg =>
            by_cases h : i.val < 134106
            case pos =>
              have hir : i = (134105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134105
            case neg =>
              by_cases h : i.val < 134107
              case pos =>
                have hir : i = (134106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134106
              case neg =>
                have hir : i = (134107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134107
        case neg =>
          by_cases h : i.val < 134111
          case pos =>
            by_cases h : i.val < 134109
            case pos =>
              have hir : i = (134108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134108
            case neg =>
              by_cases h : i.val < 134110
              case pos =>
                have hir : i = (134109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134109
              case neg =>
                have hir : i = (134110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134110
          case neg =>
            by_cases h : i.val < 134113
            case pos =>
              by_cases h : i.val < 134112
              case pos =>
                have hir : i = (134111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134111
              case neg =>
                have hir : i = (134112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134112
            case neg =>
              by_cases h : i.val < 134114
              case pos =>
                have hir : i = (134113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134113
              case neg =>
                have hir : i = (134114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134114
    case neg =>
      by_cases h : i.val < 134127
      case pos =>
        by_cases h : i.val < 134121
        case pos =>
          by_cases h : i.val < 134118
          case pos =>
            by_cases h : i.val < 134116
            case pos =>
              have hir : i = (134115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134115
            case neg =>
              by_cases h : i.val < 134117
              case pos =>
                have hir : i = (134116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134116
              case neg =>
                have hir : i = (134117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134117
          case neg =>
            by_cases h : i.val < 134119
            case pos =>
              have hir : i = (134118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134118
            case neg =>
              by_cases h : i.val < 134120
              case pos =>
                have hir : i = (134119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134119
              case neg =>
                have hir : i = (134120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134120
        case neg =>
          by_cases h : i.val < 134124
          case pos =>
            by_cases h : i.val < 134122
            case pos =>
              have hir : i = (134121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134121
            case neg =>
              by_cases h : i.val < 134123
              case pos =>
                have hir : i = (134122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134122
              case neg =>
                have hir : i = (134123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134123
          case neg =>
            by_cases h : i.val < 134125
            case pos =>
              have hir : i = (134124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134124
            case neg =>
              by_cases h : i.val < 134126
              case pos =>
                have hir : i = (134125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134125
              case neg =>
                have hir : i = (134126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134126
      case neg =>
        by_cases h : i.val < 134133
        case pos =>
          by_cases h : i.val < 134130
          case pos =>
            by_cases h : i.val < 134128
            case pos =>
              have hir : i = (134127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134127
            case neg =>
              by_cases h : i.val < 134129
              case pos =>
                have hir : i = (134128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134128
              case neg =>
                have hir : i = (134129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134129
          case neg =>
            by_cases h : i.val < 134131
            case pos =>
              have hir : i = (134130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134130
            case neg =>
              by_cases h : i.val < 134132
              case pos =>
                have hir : i = (134131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134131
              case neg =>
                have hir : i = (134132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134132
        case neg =>
          by_cases h : i.val < 134136
          case pos =>
            by_cases h : i.val < 134134
            case pos =>
              have hir : i = (134133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134133
            case neg =>
              by_cases h : i.val < 134135
              case pos =>
                have hir : i = (134134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134134
              case neg =>
                have hir : i = (134135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134135
          case neg =>
            by_cases h : i.val < 134138
            case pos =>
              by_cases h : i.val < 134137
              case pos =>
                have hir : i = (134136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134136
              case neg =>
                have hir : i = (134137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134137
            case neg =>
              by_cases h : i.val < 134139
              case pos =>
                have hir : i = (134138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134138
              case neg =>
                have hir : i = (134139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I004

/-- The complete scalar relation interval [134140,134240). -/
theorem I005 (i : Fin 149155) (hlo : 134140 ≤ i.val) (hhi : i.val < 134240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 134190
  case pos =>
    by_cases h : i.val < 134165
    case pos =>
      by_cases h : i.val < 134152
      case pos =>
        by_cases h : i.val < 134146
        case pos =>
          by_cases h : i.val < 134143
          case pos =>
            by_cases h : i.val < 134141
            case pos =>
              have hir : i = (134140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134140
            case neg =>
              by_cases h : i.val < 134142
              case pos =>
                have hir : i = (134141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134141
              case neg =>
                have hir : i = (134142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134142
          case neg =>
            by_cases h : i.val < 134144
            case pos =>
              have hir : i = (134143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134143
            case neg =>
              by_cases h : i.val < 134145
              case pos =>
                have hir : i = (134144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134144
              case neg =>
                have hir : i = (134145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134145
        case neg =>
          by_cases h : i.val < 134149
          case pos =>
            by_cases h : i.val < 134147
            case pos =>
              have hir : i = (134146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134146
            case neg =>
              by_cases h : i.val < 134148
              case pos =>
                have hir : i = (134147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134147
              case neg =>
                have hir : i = (134148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134148
          case neg =>
            by_cases h : i.val < 134150
            case pos =>
              have hir : i = (134149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134149
            case neg =>
              by_cases h : i.val < 134151
              case pos =>
                have hir : i = (134150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134150
              case neg =>
                have hir : i = (134151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134151
      case neg =>
        by_cases h : i.val < 134158
        case pos =>
          by_cases h : i.val < 134155
          case pos =>
            by_cases h : i.val < 134153
            case pos =>
              have hir : i = (134152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134152
            case neg =>
              by_cases h : i.val < 134154
              case pos =>
                have hir : i = (134153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134153
              case neg =>
                have hir : i = (134154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134154
          case neg =>
            by_cases h : i.val < 134156
            case pos =>
              have hir : i = (134155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134155
            case neg =>
              by_cases h : i.val < 134157
              case pos =>
                have hir : i = (134156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134156
              case neg =>
                have hir : i = (134157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134157
        case neg =>
          by_cases h : i.val < 134161
          case pos =>
            by_cases h : i.val < 134159
            case pos =>
              have hir : i = (134158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134158
            case neg =>
              by_cases h : i.val < 134160
              case pos =>
                have hir : i = (134159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134159
              case neg =>
                have hir : i = (134160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134160
          case neg =>
            by_cases h : i.val < 134163
            case pos =>
              by_cases h : i.val < 134162
              case pos =>
                have hir : i = (134161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134161
              case neg =>
                have hir : i = (134162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134162
            case neg =>
              by_cases h : i.val < 134164
              case pos =>
                have hir : i = (134163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134163
              case neg =>
                have hir : i = (134164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134164
    case neg =>
      by_cases h : i.val < 134177
      case pos =>
        by_cases h : i.val < 134171
        case pos =>
          by_cases h : i.val < 134168
          case pos =>
            by_cases h : i.val < 134166
            case pos =>
              have hir : i = (134165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134165
            case neg =>
              by_cases h : i.val < 134167
              case pos =>
                have hir : i = (134166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134166
              case neg =>
                have hir : i = (134167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134167
          case neg =>
            by_cases h : i.val < 134169
            case pos =>
              have hir : i = (134168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134168
            case neg =>
              by_cases h : i.val < 134170
              case pos =>
                have hir : i = (134169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134169
              case neg =>
                have hir : i = (134170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134170
        case neg =>
          by_cases h : i.val < 134174
          case pos =>
            by_cases h : i.val < 134172
            case pos =>
              have hir : i = (134171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134171
            case neg =>
              by_cases h : i.val < 134173
              case pos =>
                have hir : i = (134172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134172
              case neg =>
                have hir : i = (134173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134173
          case neg =>
            by_cases h : i.val < 134175
            case pos =>
              have hir : i = (134174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134174
            case neg =>
              by_cases h : i.val < 134176
              case pos =>
                have hir : i = (134175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134175
              case neg =>
                have hir : i = (134176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134176
      case neg =>
        by_cases h : i.val < 134183
        case pos =>
          by_cases h : i.val < 134180
          case pos =>
            by_cases h : i.val < 134178
            case pos =>
              have hir : i = (134177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134177
            case neg =>
              by_cases h : i.val < 134179
              case pos =>
                have hir : i = (134178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134178
              case neg =>
                have hir : i = (134179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134179
          case neg =>
            by_cases h : i.val < 134181
            case pos =>
              have hir : i = (134180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134180
            case neg =>
              by_cases h : i.val < 134182
              case pos =>
                have hir : i = (134181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134181
              case neg =>
                have hir : i = (134182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134182
        case neg =>
          by_cases h : i.val < 134186
          case pos =>
            by_cases h : i.val < 134184
            case pos =>
              have hir : i = (134183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134183
            case neg =>
              by_cases h : i.val < 134185
              case pos =>
                have hir : i = (134184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134184
              case neg =>
                have hir : i = (134185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134185
          case neg =>
            by_cases h : i.val < 134188
            case pos =>
              by_cases h : i.val < 134187
              case pos =>
                have hir : i = (134186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134186
              case neg =>
                have hir : i = (134187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134187
            case neg =>
              by_cases h : i.val < 134189
              case pos =>
                have hir : i = (134188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134188
              case neg =>
                have hir : i = (134189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134189
  case neg =>
    by_cases h : i.val < 134215
    case pos =>
      by_cases h : i.val < 134202
      case pos =>
        by_cases h : i.val < 134196
        case pos =>
          by_cases h : i.val < 134193
          case pos =>
            by_cases h : i.val < 134191
            case pos =>
              have hir : i = (134190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134190
            case neg =>
              by_cases h : i.val < 134192
              case pos =>
                have hir : i = (134191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134191
              case neg =>
                have hir : i = (134192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134192
          case neg =>
            by_cases h : i.val < 134194
            case pos =>
              have hir : i = (134193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134193
            case neg =>
              by_cases h : i.val < 134195
              case pos =>
                have hir : i = (134194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134194
              case neg =>
                have hir : i = (134195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134195
        case neg =>
          by_cases h : i.val < 134199
          case pos =>
            by_cases h : i.val < 134197
            case pos =>
              have hir : i = (134196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134196
            case neg =>
              by_cases h : i.val < 134198
              case pos =>
                have hir : i = (134197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134197
              case neg =>
                have hir : i = (134198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134198
          case neg =>
            by_cases h : i.val < 134200
            case pos =>
              have hir : i = (134199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134199
            case neg =>
              by_cases h : i.val < 134201
              case pos =>
                have hir : i = (134200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134200
              case neg =>
                have hir : i = (134201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134201
      case neg =>
        by_cases h : i.val < 134208
        case pos =>
          by_cases h : i.val < 134205
          case pos =>
            by_cases h : i.val < 134203
            case pos =>
              have hir : i = (134202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134202
            case neg =>
              by_cases h : i.val < 134204
              case pos =>
                have hir : i = (134203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134203
              case neg =>
                have hir : i = (134204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134204
          case neg =>
            by_cases h : i.val < 134206
            case pos =>
              have hir : i = (134205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134205
            case neg =>
              by_cases h : i.val < 134207
              case pos =>
                have hir : i = (134206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134206
              case neg =>
                have hir : i = (134207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134207
        case neg =>
          by_cases h : i.val < 134211
          case pos =>
            by_cases h : i.val < 134209
            case pos =>
              have hir : i = (134208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134208
            case neg =>
              by_cases h : i.val < 134210
              case pos =>
                have hir : i = (134209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134209
              case neg =>
                have hir : i = (134210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134210
          case neg =>
            by_cases h : i.val < 134213
            case pos =>
              by_cases h : i.val < 134212
              case pos =>
                have hir : i = (134211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134211
              case neg =>
                have hir : i = (134212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134212
            case neg =>
              by_cases h : i.val < 134214
              case pos =>
                have hir : i = (134213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134213
              case neg =>
                have hir : i = (134214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134214
    case neg =>
      by_cases h : i.val < 134227
      case pos =>
        by_cases h : i.val < 134221
        case pos =>
          by_cases h : i.val < 134218
          case pos =>
            by_cases h : i.val < 134216
            case pos =>
              have hir : i = (134215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134215
            case neg =>
              by_cases h : i.val < 134217
              case pos =>
                have hir : i = (134216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134216
              case neg =>
                have hir : i = (134217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134217
          case neg =>
            by_cases h : i.val < 134219
            case pos =>
              have hir : i = (134218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134218
            case neg =>
              by_cases h : i.val < 134220
              case pos =>
                have hir : i = (134219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134219
              case neg =>
                have hir : i = (134220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134220
        case neg =>
          by_cases h : i.val < 134224
          case pos =>
            by_cases h : i.val < 134222
            case pos =>
              have hir : i = (134221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134221
            case neg =>
              by_cases h : i.val < 134223
              case pos =>
                have hir : i = (134222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134222
              case neg =>
                have hir : i = (134223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134223
          case neg =>
            by_cases h : i.val < 134225
            case pos =>
              have hir : i = (134224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134224
            case neg =>
              by_cases h : i.val < 134226
              case pos =>
                have hir : i = (134225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134225
              case neg =>
                have hir : i = (134226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134226
      case neg =>
        by_cases h : i.val < 134233
        case pos =>
          by_cases h : i.val < 134230
          case pos =>
            by_cases h : i.val < 134228
            case pos =>
              have hir : i = (134227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134227
            case neg =>
              by_cases h : i.val < 134229
              case pos =>
                have hir : i = (134228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134228
              case neg =>
                have hir : i = (134229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134229
          case neg =>
            by_cases h : i.val < 134231
            case pos =>
              have hir : i = (134230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134230
            case neg =>
              by_cases h : i.val < 134232
              case pos =>
                have hir : i = (134231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134231
              case neg =>
                have hir : i = (134232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134232
        case neg =>
          by_cases h : i.val < 134236
          case pos =>
            by_cases h : i.val < 134234
            case pos =>
              have hir : i = (134233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134233
            case neg =>
              by_cases h : i.val < 134235
              case pos =>
                have hir : i = (134234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134234
              case neg =>
                have hir : i = (134235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134235
          case neg =>
            by_cases h : i.val < 134238
            case pos =>
              by_cases h : i.val < 134237
              case pos =>
                have hir : i = (134236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134236
              case neg =>
                have hir : i = (134237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134237
            case neg =>
              by_cases h : i.val < 134239
              case pos =>
                have hir : i = (134238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134238
              case neg =>
                have hir : i = (134239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I005

/-- The complete scalar relation interval [134240,134340). -/
theorem I006 (i : Fin 149155) (hlo : 134240 ≤ i.val) (hhi : i.val < 134340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 134290
  case pos =>
    by_cases h : i.val < 134265
    case pos =>
      by_cases h : i.val < 134252
      case pos =>
        by_cases h : i.val < 134246
        case pos =>
          by_cases h : i.val < 134243
          case pos =>
            by_cases h : i.val < 134241
            case pos =>
              have hir : i = (134240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134240
            case neg =>
              by_cases h : i.val < 134242
              case pos =>
                have hir : i = (134241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134241
              case neg =>
                have hir : i = (134242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134242
          case neg =>
            by_cases h : i.val < 134244
            case pos =>
              have hir : i = (134243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134243
            case neg =>
              by_cases h : i.val < 134245
              case pos =>
                have hir : i = (134244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134244
              case neg =>
                have hir : i = (134245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134245
        case neg =>
          by_cases h : i.val < 134249
          case pos =>
            by_cases h : i.val < 134247
            case pos =>
              have hir : i = (134246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134246
            case neg =>
              by_cases h : i.val < 134248
              case pos =>
                have hir : i = (134247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134247
              case neg =>
                have hir : i = (134248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134248
          case neg =>
            by_cases h : i.val < 134250
            case pos =>
              have hir : i = (134249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134249
            case neg =>
              by_cases h : i.val < 134251
              case pos =>
                have hir : i = (134250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134250
              case neg =>
                have hir : i = (134251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134251
      case neg =>
        by_cases h : i.val < 134258
        case pos =>
          by_cases h : i.val < 134255
          case pos =>
            by_cases h : i.val < 134253
            case pos =>
              have hir : i = (134252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134252
            case neg =>
              by_cases h : i.val < 134254
              case pos =>
                have hir : i = (134253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134253
              case neg =>
                have hir : i = (134254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134254
          case neg =>
            by_cases h : i.val < 134256
            case pos =>
              have hir : i = (134255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134255
            case neg =>
              by_cases h : i.val < 134257
              case pos =>
                have hir : i = (134256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134256
              case neg =>
                have hir : i = (134257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134257
        case neg =>
          by_cases h : i.val < 134261
          case pos =>
            by_cases h : i.val < 134259
            case pos =>
              have hir : i = (134258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134258
            case neg =>
              by_cases h : i.val < 134260
              case pos =>
                have hir : i = (134259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134259
              case neg =>
                have hir : i = (134260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134260
          case neg =>
            by_cases h : i.val < 134263
            case pos =>
              by_cases h : i.val < 134262
              case pos =>
                have hir : i = (134261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134261
              case neg =>
                have hir : i = (134262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134262
            case neg =>
              by_cases h : i.val < 134264
              case pos =>
                have hir : i = (134263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134263
              case neg =>
                have hir : i = (134264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134264
    case neg =>
      by_cases h : i.val < 134277
      case pos =>
        by_cases h : i.val < 134271
        case pos =>
          by_cases h : i.val < 134268
          case pos =>
            by_cases h : i.val < 134266
            case pos =>
              have hir : i = (134265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134265
            case neg =>
              by_cases h : i.val < 134267
              case pos =>
                have hir : i = (134266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134266
              case neg =>
                have hir : i = (134267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134267
          case neg =>
            by_cases h : i.val < 134269
            case pos =>
              have hir : i = (134268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134268
            case neg =>
              by_cases h : i.val < 134270
              case pos =>
                have hir : i = (134269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134269
              case neg =>
                have hir : i = (134270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134270
        case neg =>
          by_cases h : i.val < 134274
          case pos =>
            by_cases h : i.val < 134272
            case pos =>
              have hir : i = (134271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134271
            case neg =>
              by_cases h : i.val < 134273
              case pos =>
                have hir : i = (134272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134272
              case neg =>
                have hir : i = (134273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134273
          case neg =>
            by_cases h : i.val < 134275
            case pos =>
              have hir : i = (134274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134274
            case neg =>
              by_cases h : i.val < 134276
              case pos =>
                have hir : i = (134275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134275
              case neg =>
                have hir : i = (134276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134276
      case neg =>
        by_cases h : i.val < 134283
        case pos =>
          by_cases h : i.val < 134280
          case pos =>
            by_cases h : i.val < 134278
            case pos =>
              have hir : i = (134277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134277
            case neg =>
              by_cases h : i.val < 134279
              case pos =>
                have hir : i = (134278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134278
              case neg =>
                have hir : i = (134279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134279
          case neg =>
            by_cases h : i.val < 134281
            case pos =>
              have hir : i = (134280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134280
            case neg =>
              by_cases h : i.val < 134282
              case pos =>
                have hir : i = (134281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134281
              case neg =>
                have hir : i = (134282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134282
        case neg =>
          by_cases h : i.val < 134286
          case pos =>
            by_cases h : i.val < 134284
            case pos =>
              have hir : i = (134283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134283
            case neg =>
              by_cases h : i.val < 134285
              case pos =>
                have hir : i = (134284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134284
              case neg =>
                have hir : i = (134285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134285
          case neg =>
            by_cases h : i.val < 134288
            case pos =>
              by_cases h : i.val < 134287
              case pos =>
                have hir : i = (134286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134286
              case neg =>
                have hir : i = (134287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134287
            case neg =>
              by_cases h : i.val < 134289
              case pos =>
                have hir : i = (134288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134288
              case neg =>
                have hir : i = (134289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134289
  case neg =>
    by_cases h : i.val < 134315
    case pos =>
      by_cases h : i.val < 134302
      case pos =>
        by_cases h : i.val < 134296
        case pos =>
          by_cases h : i.val < 134293
          case pos =>
            by_cases h : i.val < 134291
            case pos =>
              have hir : i = (134290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134290
            case neg =>
              by_cases h : i.val < 134292
              case pos =>
                have hir : i = (134291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134291
              case neg =>
                have hir : i = (134292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134292
          case neg =>
            by_cases h : i.val < 134294
            case pos =>
              have hir : i = (134293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134293
            case neg =>
              by_cases h : i.val < 134295
              case pos =>
                have hir : i = (134294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134294
              case neg =>
                have hir : i = (134295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134295
        case neg =>
          by_cases h : i.val < 134299
          case pos =>
            by_cases h : i.val < 134297
            case pos =>
              have hir : i = (134296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134296
            case neg =>
              by_cases h : i.val < 134298
              case pos =>
                have hir : i = (134297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134297
              case neg =>
                have hir : i = (134298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134298
          case neg =>
            by_cases h : i.val < 134300
            case pos =>
              have hir : i = (134299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134299
            case neg =>
              by_cases h : i.val < 134301
              case pos =>
                have hir : i = (134300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134300
              case neg =>
                have hir : i = (134301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134301
      case neg =>
        by_cases h : i.val < 134308
        case pos =>
          by_cases h : i.val < 134305
          case pos =>
            by_cases h : i.val < 134303
            case pos =>
              have hir : i = (134302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134302
            case neg =>
              by_cases h : i.val < 134304
              case pos =>
                have hir : i = (134303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134303
              case neg =>
                have hir : i = (134304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134304
          case neg =>
            by_cases h : i.val < 134306
            case pos =>
              have hir : i = (134305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134305
            case neg =>
              by_cases h : i.val < 134307
              case pos =>
                have hir : i = (134306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134306
              case neg =>
                have hir : i = (134307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134307
        case neg =>
          by_cases h : i.val < 134311
          case pos =>
            by_cases h : i.val < 134309
            case pos =>
              have hir : i = (134308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134308
            case neg =>
              by_cases h : i.val < 134310
              case pos =>
                have hir : i = (134309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134309
              case neg =>
                have hir : i = (134310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134310
          case neg =>
            by_cases h : i.val < 134313
            case pos =>
              by_cases h : i.val < 134312
              case pos =>
                have hir : i = (134311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134311
              case neg =>
                have hir : i = (134312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134312
            case neg =>
              by_cases h : i.val < 134314
              case pos =>
                have hir : i = (134313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134313
              case neg =>
                have hir : i = (134314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134314
    case neg =>
      by_cases h : i.val < 134327
      case pos =>
        by_cases h : i.val < 134321
        case pos =>
          by_cases h : i.val < 134318
          case pos =>
            by_cases h : i.val < 134316
            case pos =>
              have hir : i = (134315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134315
            case neg =>
              by_cases h : i.val < 134317
              case pos =>
                have hir : i = (134316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134316
              case neg =>
                have hir : i = (134317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134317
          case neg =>
            by_cases h : i.val < 134319
            case pos =>
              have hir : i = (134318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134318
            case neg =>
              by_cases h : i.val < 134320
              case pos =>
                have hir : i = (134319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134319
              case neg =>
                have hir : i = (134320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134320
        case neg =>
          by_cases h : i.val < 134324
          case pos =>
            by_cases h : i.val < 134322
            case pos =>
              have hir : i = (134321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134321
            case neg =>
              by_cases h : i.val < 134323
              case pos =>
                have hir : i = (134322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134322
              case neg =>
                have hir : i = (134323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134323
          case neg =>
            by_cases h : i.val < 134325
            case pos =>
              have hir : i = (134324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134324
            case neg =>
              by_cases h : i.val < 134326
              case pos =>
                have hir : i = (134325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134325
              case neg =>
                have hir : i = (134326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134326
      case neg =>
        by_cases h : i.val < 134333
        case pos =>
          by_cases h : i.val < 134330
          case pos =>
            by_cases h : i.val < 134328
            case pos =>
              have hir : i = (134327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134327
            case neg =>
              by_cases h : i.val < 134329
              case pos =>
                have hir : i = (134328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134328
              case neg =>
                have hir : i = (134329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134329
          case neg =>
            by_cases h : i.val < 134331
            case pos =>
              have hir : i = (134330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134330
            case neg =>
              by_cases h : i.val < 134332
              case pos =>
                have hir : i = (134331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134331
              case neg =>
                have hir : i = (134332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134332
        case neg =>
          by_cases h : i.val < 134336
          case pos =>
            by_cases h : i.val < 134334
            case pos =>
              have hir : i = (134333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134333
            case neg =>
              by_cases h : i.val < 134335
              case pos =>
                have hir : i = (134334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134334
              case neg =>
                have hir : i = (134335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134335
          case neg =>
            by_cases h : i.val < 134338
            case pos =>
              by_cases h : i.val < 134337
              case pos =>
                have hir : i = (134336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134336
              case neg =>
                have hir : i = (134337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134337
            case neg =>
              by_cases h : i.val < 134339
              case pos =>
                have hir : i = (134338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134338
              case neg =>
                have hir : i = (134339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I006

/-- The complete scalar relation interval [134340,134440). -/
theorem I007 (i : Fin 149155) (hlo : 134340 ≤ i.val) (hhi : i.val < 134440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 134390
  case pos =>
    by_cases h : i.val < 134365
    case pos =>
      by_cases h : i.val < 134352
      case pos =>
        by_cases h : i.val < 134346
        case pos =>
          by_cases h : i.val < 134343
          case pos =>
            by_cases h : i.val < 134341
            case pos =>
              have hir : i = (134340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134340
            case neg =>
              by_cases h : i.val < 134342
              case pos =>
                have hir : i = (134341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134341
              case neg =>
                have hir : i = (134342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134342
          case neg =>
            by_cases h : i.val < 134344
            case pos =>
              have hir : i = (134343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134343
            case neg =>
              by_cases h : i.val < 134345
              case pos =>
                have hir : i = (134344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134344
              case neg =>
                have hir : i = (134345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134345
        case neg =>
          by_cases h : i.val < 134349
          case pos =>
            by_cases h : i.val < 134347
            case pos =>
              have hir : i = (134346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134346
            case neg =>
              by_cases h : i.val < 134348
              case pos =>
                have hir : i = (134347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134347
              case neg =>
                have hir : i = (134348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134348
          case neg =>
            by_cases h : i.val < 134350
            case pos =>
              have hir : i = (134349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134349
            case neg =>
              by_cases h : i.val < 134351
              case pos =>
                have hir : i = (134350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134350
              case neg =>
                have hir : i = (134351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134351
      case neg =>
        by_cases h : i.val < 134358
        case pos =>
          by_cases h : i.val < 134355
          case pos =>
            by_cases h : i.val < 134353
            case pos =>
              have hir : i = (134352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134352
            case neg =>
              by_cases h : i.val < 134354
              case pos =>
                have hir : i = (134353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134353
              case neg =>
                have hir : i = (134354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134354
          case neg =>
            by_cases h : i.val < 134356
            case pos =>
              have hir : i = (134355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134355
            case neg =>
              by_cases h : i.val < 134357
              case pos =>
                have hir : i = (134356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134356
              case neg =>
                have hir : i = (134357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134357
        case neg =>
          by_cases h : i.val < 134361
          case pos =>
            by_cases h : i.val < 134359
            case pos =>
              have hir : i = (134358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134358
            case neg =>
              by_cases h : i.val < 134360
              case pos =>
                have hir : i = (134359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134359
              case neg =>
                have hir : i = (134360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134360
          case neg =>
            by_cases h : i.val < 134363
            case pos =>
              by_cases h : i.val < 134362
              case pos =>
                have hir : i = (134361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134361
              case neg =>
                have hir : i = (134362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134362
            case neg =>
              by_cases h : i.val < 134364
              case pos =>
                have hir : i = (134363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134363
              case neg =>
                have hir : i = (134364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134364
    case neg =>
      by_cases h : i.val < 134377
      case pos =>
        by_cases h : i.val < 134371
        case pos =>
          by_cases h : i.val < 134368
          case pos =>
            by_cases h : i.val < 134366
            case pos =>
              have hir : i = (134365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134365
            case neg =>
              by_cases h : i.val < 134367
              case pos =>
                have hir : i = (134366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134366
              case neg =>
                have hir : i = (134367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134367
          case neg =>
            by_cases h : i.val < 134369
            case pos =>
              have hir : i = (134368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134368
            case neg =>
              by_cases h : i.val < 134370
              case pos =>
                have hir : i = (134369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134369
              case neg =>
                have hir : i = (134370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134370
        case neg =>
          by_cases h : i.val < 134374
          case pos =>
            by_cases h : i.val < 134372
            case pos =>
              have hir : i = (134371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134371
            case neg =>
              by_cases h : i.val < 134373
              case pos =>
                have hir : i = (134372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134372
              case neg =>
                have hir : i = (134373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134373
          case neg =>
            by_cases h : i.val < 134375
            case pos =>
              have hir : i = (134374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134374
            case neg =>
              by_cases h : i.val < 134376
              case pos =>
                have hir : i = (134375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134375
              case neg =>
                have hir : i = (134376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134376
      case neg =>
        by_cases h : i.val < 134383
        case pos =>
          by_cases h : i.val < 134380
          case pos =>
            by_cases h : i.val < 134378
            case pos =>
              have hir : i = (134377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134377
            case neg =>
              by_cases h : i.val < 134379
              case pos =>
                have hir : i = (134378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134378
              case neg =>
                have hir : i = (134379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134379
          case neg =>
            by_cases h : i.val < 134381
            case pos =>
              have hir : i = (134380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134380
            case neg =>
              by_cases h : i.val < 134382
              case pos =>
                have hir : i = (134381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134381
              case neg =>
                have hir : i = (134382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134382
        case neg =>
          by_cases h : i.val < 134386
          case pos =>
            by_cases h : i.val < 134384
            case pos =>
              have hir : i = (134383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134383
            case neg =>
              by_cases h : i.val < 134385
              case pos =>
                have hir : i = (134384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134384
              case neg =>
                have hir : i = (134385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134385
          case neg =>
            by_cases h : i.val < 134388
            case pos =>
              by_cases h : i.val < 134387
              case pos =>
                have hir : i = (134386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134386
              case neg =>
                have hir : i = (134387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134387
            case neg =>
              by_cases h : i.val < 134389
              case pos =>
                have hir : i = (134388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134388
              case neg =>
                have hir : i = (134389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134389
  case neg =>
    by_cases h : i.val < 134415
    case pos =>
      by_cases h : i.val < 134402
      case pos =>
        by_cases h : i.val < 134396
        case pos =>
          by_cases h : i.val < 134393
          case pos =>
            by_cases h : i.val < 134391
            case pos =>
              have hir : i = (134390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134390
            case neg =>
              by_cases h : i.val < 134392
              case pos =>
                have hir : i = (134391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134391
              case neg =>
                have hir : i = (134392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134392
          case neg =>
            by_cases h : i.val < 134394
            case pos =>
              have hir : i = (134393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134393
            case neg =>
              by_cases h : i.val < 134395
              case pos =>
                have hir : i = (134394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134394
              case neg =>
                have hir : i = (134395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134395
        case neg =>
          by_cases h : i.val < 134399
          case pos =>
            by_cases h : i.val < 134397
            case pos =>
              have hir : i = (134396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134396
            case neg =>
              by_cases h : i.val < 134398
              case pos =>
                have hir : i = (134397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134397
              case neg =>
                have hir : i = (134398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134398
          case neg =>
            by_cases h : i.val < 134400
            case pos =>
              have hir : i = (134399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134399
            case neg =>
              by_cases h : i.val < 134401
              case pos =>
                have hir : i = (134400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134400
              case neg =>
                have hir : i = (134401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134401
      case neg =>
        by_cases h : i.val < 134408
        case pos =>
          by_cases h : i.val < 134405
          case pos =>
            by_cases h : i.val < 134403
            case pos =>
              have hir : i = (134402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134402
            case neg =>
              by_cases h : i.val < 134404
              case pos =>
                have hir : i = (134403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134403
              case neg =>
                have hir : i = (134404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134404
          case neg =>
            by_cases h : i.val < 134406
            case pos =>
              have hir : i = (134405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134405
            case neg =>
              by_cases h : i.val < 134407
              case pos =>
                have hir : i = (134406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134406
              case neg =>
                have hir : i = (134407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134407
        case neg =>
          by_cases h : i.val < 134411
          case pos =>
            by_cases h : i.val < 134409
            case pos =>
              have hir : i = (134408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134408
            case neg =>
              by_cases h : i.val < 134410
              case pos =>
                have hir : i = (134409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134409
              case neg =>
                have hir : i = (134410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134410
          case neg =>
            by_cases h : i.val < 134413
            case pos =>
              by_cases h : i.val < 134412
              case pos =>
                have hir : i = (134411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134411
              case neg =>
                have hir : i = (134412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134412
            case neg =>
              by_cases h : i.val < 134414
              case pos =>
                have hir : i = (134413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134413
              case neg =>
                have hir : i = (134414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134414
    case neg =>
      by_cases h : i.val < 134427
      case pos =>
        by_cases h : i.val < 134421
        case pos =>
          by_cases h : i.val < 134418
          case pos =>
            by_cases h : i.val < 134416
            case pos =>
              have hir : i = (134415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134415
            case neg =>
              by_cases h : i.val < 134417
              case pos =>
                have hir : i = (134416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134416
              case neg =>
                have hir : i = (134417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134417
          case neg =>
            by_cases h : i.val < 134419
            case pos =>
              have hir : i = (134418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134418
            case neg =>
              by_cases h : i.val < 134420
              case pos =>
                have hir : i = (134419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134419
              case neg =>
                have hir : i = (134420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134420
        case neg =>
          by_cases h : i.val < 134424
          case pos =>
            by_cases h : i.val < 134422
            case pos =>
              have hir : i = (134421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134421
            case neg =>
              by_cases h : i.val < 134423
              case pos =>
                have hir : i = (134422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134422
              case neg =>
                have hir : i = (134423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134423
          case neg =>
            by_cases h : i.val < 134425
            case pos =>
              have hir : i = (134424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134424
            case neg =>
              by_cases h : i.val < 134426
              case pos =>
                have hir : i = (134425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134425
              case neg =>
                have hir : i = (134426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134426
      case neg =>
        by_cases h : i.val < 134433
        case pos =>
          by_cases h : i.val < 134430
          case pos =>
            by_cases h : i.val < 134428
            case pos =>
              have hir : i = (134427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134427
            case neg =>
              by_cases h : i.val < 134429
              case pos =>
                have hir : i = (134428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134428
              case neg =>
                have hir : i = (134429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134429
          case neg =>
            by_cases h : i.val < 134431
            case pos =>
              have hir : i = (134430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134430
            case neg =>
              by_cases h : i.val < 134432
              case pos =>
                have hir : i = (134431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134431
              case neg =>
                have hir : i = (134432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134432
        case neg =>
          by_cases h : i.val < 134436
          case pos =>
            by_cases h : i.val < 134434
            case pos =>
              have hir : i = (134433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134433
            case neg =>
              by_cases h : i.val < 134435
              case pos =>
                have hir : i = (134434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134434
              case neg =>
                have hir : i = (134435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134435
          case neg =>
            by_cases h : i.val < 134438
            case pos =>
              by_cases h : i.val < 134437
              case pos =>
                have hir : i = (134436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134436
              case neg =>
                have hir : i = (134437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134437
            case neg =>
              by_cases h : i.val < 134439
              case pos =>
                have hir : i = (134438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134438
              case neg =>
                have hir : i = (134439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I007

/-- The complete scalar relation interval [134440,134540). -/
theorem I008 (i : Fin 149155) (hlo : 134440 ≤ i.val) (hhi : i.val < 134540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 134490
  case pos =>
    by_cases h : i.val < 134465
    case pos =>
      by_cases h : i.val < 134452
      case pos =>
        by_cases h : i.val < 134446
        case pos =>
          by_cases h : i.val < 134443
          case pos =>
            by_cases h : i.val < 134441
            case pos =>
              have hir : i = (134440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134440
            case neg =>
              by_cases h : i.val < 134442
              case pos =>
                have hir : i = (134441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134441
              case neg =>
                have hir : i = (134442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134442
          case neg =>
            by_cases h : i.val < 134444
            case pos =>
              have hir : i = (134443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134443
            case neg =>
              by_cases h : i.val < 134445
              case pos =>
                have hir : i = (134444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134444
              case neg =>
                have hir : i = (134445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134445
        case neg =>
          by_cases h : i.val < 134449
          case pos =>
            by_cases h : i.val < 134447
            case pos =>
              have hir : i = (134446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134446
            case neg =>
              by_cases h : i.val < 134448
              case pos =>
                have hir : i = (134447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28SpecialRow48463.ordinaryPi_A_row_134447
              case neg =>
                have hir : i = (134448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134448
          case neg =>
            by_cases h : i.val < 134450
            case pos =>
              have hir : i = (134449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134449
            case neg =>
              by_cases h : i.val < 134451
              case pos =>
                have hir : i = (134450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134450
              case neg =>
                have hir : i = (134451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134451
      case neg =>
        by_cases h : i.val < 134458
        case pos =>
          by_cases h : i.val < 134455
          case pos =>
            by_cases h : i.val < 134453
            case pos =>
              have hir : i = (134452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134452
            case neg =>
              by_cases h : i.val < 134454
              case pos =>
                have hir : i = (134453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134453
              case neg =>
                have hir : i = (134454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134454
          case neg =>
            by_cases h : i.val < 134456
            case pos =>
              have hir : i = (134455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134455
            case neg =>
              by_cases h : i.val < 134457
              case pos =>
                have hir : i = (134456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134456
              case neg =>
                have hir : i = (134457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134457
        case neg =>
          by_cases h : i.val < 134461
          case pos =>
            by_cases h : i.val < 134459
            case pos =>
              have hir : i = (134458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134458
            case neg =>
              by_cases h : i.val < 134460
              case pos =>
                have hir : i = (134459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134459
              case neg =>
                have hir : i = (134460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134460
          case neg =>
            by_cases h : i.val < 134463
            case pos =>
              by_cases h : i.val < 134462
              case pos =>
                have hir : i = (134461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134461
              case neg =>
                have hir : i = (134462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134462
            case neg =>
              by_cases h : i.val < 134464
              case pos =>
                have hir : i = (134463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134463
              case neg =>
                have hir : i = (134464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134464
    case neg =>
      by_cases h : i.val < 134477
      case pos =>
        by_cases h : i.val < 134471
        case pos =>
          by_cases h : i.val < 134468
          case pos =>
            by_cases h : i.val < 134466
            case pos =>
              have hir : i = (134465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134465
            case neg =>
              by_cases h : i.val < 134467
              case pos =>
                have hir : i = (134466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134466
              case neg =>
                have hir : i = (134467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134467
          case neg =>
            by_cases h : i.val < 134469
            case pos =>
              have hir : i = (134468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134468
            case neg =>
              by_cases h : i.val < 134470
              case pos =>
                have hir : i = (134469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134469
              case neg =>
                have hir : i = (134470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134470
        case neg =>
          by_cases h : i.val < 134474
          case pos =>
            by_cases h : i.val < 134472
            case pos =>
              have hir : i = (134471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134471
            case neg =>
              by_cases h : i.val < 134473
              case pos =>
                have hir : i = (134472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134472
              case neg =>
                have hir : i = (134473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134473
          case neg =>
            by_cases h : i.val < 134475
            case pos =>
              have hir : i = (134474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134474
            case neg =>
              by_cases h : i.val < 134476
              case pos =>
                have hir : i = (134475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134475
              case neg =>
                have hir : i = (134476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134476
      case neg =>
        by_cases h : i.val < 134483
        case pos =>
          by_cases h : i.val < 134480
          case pos =>
            by_cases h : i.val < 134478
            case pos =>
              have hir : i = (134477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134477
            case neg =>
              by_cases h : i.val < 134479
              case pos =>
                have hir : i = (134478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134478
              case neg =>
                have hir : i = (134479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134479
          case neg =>
            by_cases h : i.val < 134481
            case pos =>
              have hir : i = (134480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134480
            case neg =>
              by_cases h : i.val < 134482
              case pos =>
                have hir : i = (134481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134481
              case neg =>
                have hir : i = (134482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134482
        case neg =>
          by_cases h : i.val < 134486
          case pos =>
            by_cases h : i.val < 134484
            case pos =>
              have hir : i = (134483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134483
            case neg =>
              by_cases h : i.val < 134485
              case pos =>
                have hir : i = (134484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134484
              case neg =>
                have hir : i = (134485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134485
          case neg =>
            by_cases h : i.val < 134488
            case pos =>
              by_cases h : i.val < 134487
              case pos =>
                have hir : i = (134486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134486
              case neg =>
                have hir : i = (134487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134487
            case neg =>
              by_cases h : i.val < 134489
              case pos =>
                have hir : i = (134488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134488
              case neg =>
                have hir : i = (134489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134489
  case neg =>
    by_cases h : i.val < 134515
    case pos =>
      by_cases h : i.val < 134502
      case pos =>
        by_cases h : i.val < 134496
        case pos =>
          by_cases h : i.val < 134493
          case pos =>
            by_cases h : i.val < 134491
            case pos =>
              have hir : i = (134490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134490
            case neg =>
              by_cases h : i.val < 134492
              case pos =>
                have hir : i = (134491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134491
              case neg =>
                have hir : i = (134492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134492
          case neg =>
            by_cases h : i.val < 134494
            case pos =>
              have hir : i = (134493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134493
            case neg =>
              by_cases h : i.val < 134495
              case pos =>
                have hir : i = (134494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134494
              case neg =>
                have hir : i = (134495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134495
        case neg =>
          by_cases h : i.val < 134499
          case pos =>
            by_cases h : i.val < 134497
            case pos =>
              have hir : i = (134496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134496
            case neg =>
              by_cases h : i.val < 134498
              case pos =>
                have hir : i = (134497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134497
              case neg =>
                have hir : i = (134498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134498
          case neg =>
            by_cases h : i.val < 134500
            case pos =>
              have hir : i = (134499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134499
            case neg =>
              by_cases h : i.val < 134501
              case pos =>
                have hir : i = (134500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134500
              case neg =>
                have hir : i = (134501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134501
      case neg =>
        by_cases h : i.val < 134508
        case pos =>
          by_cases h : i.val < 134505
          case pos =>
            by_cases h : i.val < 134503
            case pos =>
              have hir : i = (134502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134502
            case neg =>
              by_cases h : i.val < 134504
              case pos =>
                have hir : i = (134503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134503
              case neg =>
                have hir : i = (134504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134504
          case neg =>
            by_cases h : i.val < 134506
            case pos =>
              have hir : i = (134505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134505
            case neg =>
              by_cases h : i.val < 134507
              case pos =>
                have hir : i = (134506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134506
              case neg =>
                have hir : i = (134507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134507
        case neg =>
          by_cases h : i.val < 134511
          case pos =>
            by_cases h : i.val < 134509
            case pos =>
              have hir : i = (134508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134508
            case neg =>
              by_cases h : i.val < 134510
              case pos =>
                have hir : i = (134509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134509
              case neg =>
                have hir : i = (134510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134510
          case neg =>
            by_cases h : i.val < 134513
            case pos =>
              by_cases h : i.val < 134512
              case pos =>
                have hir : i = (134511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134511
              case neg =>
                have hir : i = (134512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134512
            case neg =>
              by_cases h : i.val < 134514
              case pos =>
                have hir : i = (134513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134513
              case neg =>
                have hir : i = (134514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134514
    case neg =>
      by_cases h : i.val < 134527
      case pos =>
        by_cases h : i.val < 134521
        case pos =>
          by_cases h : i.val < 134518
          case pos =>
            by_cases h : i.val < 134516
            case pos =>
              have hir : i = (134515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134515
            case neg =>
              by_cases h : i.val < 134517
              case pos =>
                have hir : i = (134516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134516
              case neg =>
                have hir : i = (134517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134517
          case neg =>
            by_cases h : i.val < 134519
            case pos =>
              have hir : i = (134518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134518
            case neg =>
              by_cases h : i.val < 134520
              case pos =>
                have hir : i = (134519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134519
              case neg =>
                have hir : i = (134520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134520
        case neg =>
          by_cases h : i.val < 134524
          case pos =>
            by_cases h : i.val < 134522
            case pos =>
              have hir : i = (134521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134521
            case neg =>
              by_cases h : i.val < 134523
              case pos =>
                have hir : i = (134522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134522
              case neg =>
                have hir : i = (134523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134523
          case neg =>
            by_cases h : i.val < 134525
            case pos =>
              have hir : i = (134524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134524
            case neg =>
              by_cases h : i.val < 134526
              case pos =>
                have hir : i = (134525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134525
              case neg =>
                have hir : i = (134526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134526
      case neg =>
        by_cases h : i.val < 134533
        case pos =>
          by_cases h : i.val < 134530
          case pos =>
            by_cases h : i.val < 134528
            case pos =>
              have hir : i = (134527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134527
            case neg =>
              by_cases h : i.val < 134529
              case pos =>
                have hir : i = (134528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134528
              case neg =>
                have hir : i = (134529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134529
          case neg =>
            by_cases h : i.val < 134531
            case pos =>
              have hir : i = (134530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134530
            case neg =>
              by_cases h : i.val < 134532
              case pos =>
                have hir : i = (134531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134531
              case neg =>
                have hir : i = (134532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134532
        case neg =>
          by_cases h : i.val < 134536
          case pos =>
            by_cases h : i.val < 134534
            case pos =>
              have hir : i = (134533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134533
            case neg =>
              by_cases h : i.val < 134535
              case pos =>
                have hir : i = (134534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134534
              case neg =>
                have hir : i = (134535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134535
          case neg =>
            by_cases h : i.val < 134538
            case pos =>
              by_cases h : i.val < 134537
              case pos =>
                have hir : i = (134536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134536
              case neg =>
                have hir : i = (134537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134537
            case neg =>
              by_cases h : i.val < 134539
              case pos =>
                have hir : i = (134538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134538
              case neg =>
                have hir : i = (134539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I008

/-- The complete scalar relation interval [134540,134640). -/
theorem I009 (i : Fin 149155) (hlo : 134540 ≤ i.val) (hhi : i.val < 134640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 134590
  case pos =>
    by_cases h : i.val < 134565
    case pos =>
      by_cases h : i.val < 134552
      case pos =>
        by_cases h : i.val < 134546
        case pos =>
          by_cases h : i.val < 134543
          case pos =>
            by_cases h : i.val < 134541
            case pos =>
              have hir : i = (134540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134540
            case neg =>
              by_cases h : i.val < 134542
              case pos =>
                have hir : i = (134541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134541
              case neg =>
                have hir : i = (134542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134542
          case neg =>
            by_cases h : i.val < 134544
            case pos =>
              have hir : i = (134543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134543
            case neg =>
              by_cases h : i.val < 134545
              case pos =>
                have hir : i = (134544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134544
              case neg =>
                have hir : i = (134545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134545
        case neg =>
          by_cases h : i.val < 134549
          case pos =>
            by_cases h : i.val < 134547
            case pos =>
              have hir : i = (134546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134546
            case neg =>
              by_cases h : i.val < 134548
              case pos =>
                have hir : i = (134547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134547
              case neg =>
                have hir : i = (134548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134548
          case neg =>
            by_cases h : i.val < 134550
            case pos =>
              have hir : i = (134549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134549
            case neg =>
              by_cases h : i.val < 134551
              case pos =>
                have hir : i = (134550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134550
              case neg =>
                have hir : i = (134551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134551
      case neg =>
        by_cases h : i.val < 134558
        case pos =>
          by_cases h : i.val < 134555
          case pos =>
            by_cases h : i.val < 134553
            case pos =>
              have hir : i = (134552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134552
            case neg =>
              by_cases h : i.val < 134554
              case pos =>
                have hir : i = (134553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134553
              case neg =>
                have hir : i = (134554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134554
          case neg =>
            by_cases h : i.val < 134556
            case pos =>
              have hir : i = (134555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134555
            case neg =>
              by_cases h : i.val < 134557
              case pos =>
                have hir : i = (134556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134556
              case neg =>
                have hir : i = (134557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134557
        case neg =>
          by_cases h : i.val < 134561
          case pos =>
            by_cases h : i.val < 134559
            case pos =>
              have hir : i = (134558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134558
            case neg =>
              by_cases h : i.val < 134560
              case pos =>
                have hir : i = (134559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134559
              case neg =>
                have hir : i = (134560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134560
          case neg =>
            by_cases h : i.val < 134563
            case pos =>
              by_cases h : i.val < 134562
              case pos =>
                have hir : i = (134561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134561
              case neg =>
                have hir : i = (134562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134562
            case neg =>
              by_cases h : i.val < 134564
              case pos =>
                have hir : i = (134563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134563
              case neg =>
                have hir : i = (134564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134564
    case neg =>
      by_cases h : i.val < 134577
      case pos =>
        by_cases h : i.val < 134571
        case pos =>
          by_cases h : i.val < 134568
          case pos =>
            by_cases h : i.val < 134566
            case pos =>
              have hir : i = (134565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134565
            case neg =>
              by_cases h : i.val < 134567
              case pos =>
                have hir : i = (134566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134566
              case neg =>
                have hir : i = (134567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134567
          case neg =>
            by_cases h : i.val < 134569
            case pos =>
              have hir : i = (134568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134568
            case neg =>
              by_cases h : i.val < 134570
              case pos =>
                have hir : i = (134569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134569
              case neg =>
                have hir : i = (134570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134570
        case neg =>
          by_cases h : i.val < 134574
          case pos =>
            by_cases h : i.val < 134572
            case pos =>
              have hir : i = (134571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134571
            case neg =>
              by_cases h : i.val < 134573
              case pos =>
                have hir : i = (134572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134572
              case neg =>
                have hir : i = (134573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134573
          case neg =>
            by_cases h : i.val < 134575
            case pos =>
              have hir : i = (134574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134574
            case neg =>
              by_cases h : i.val < 134576
              case pos =>
                have hir : i = (134575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134575
              case neg =>
                have hir : i = (134576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134576
      case neg =>
        by_cases h : i.val < 134583
        case pos =>
          by_cases h : i.val < 134580
          case pos =>
            by_cases h : i.val < 134578
            case pos =>
              have hir : i = (134577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134577
            case neg =>
              by_cases h : i.val < 134579
              case pos =>
                have hir : i = (134578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134578
              case neg =>
                have hir : i = (134579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134579
          case neg =>
            by_cases h : i.val < 134581
            case pos =>
              have hir : i = (134580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134580
            case neg =>
              by_cases h : i.val < 134582
              case pos =>
                have hir : i = (134581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134581
              case neg =>
                have hir : i = (134582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134582
        case neg =>
          by_cases h : i.val < 134586
          case pos =>
            by_cases h : i.val < 134584
            case pos =>
              have hir : i = (134583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134583
            case neg =>
              by_cases h : i.val < 134585
              case pos =>
                have hir : i = (134584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134584
              case neg =>
                have hir : i = (134585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134585
          case neg =>
            by_cases h : i.val < 134588
            case pos =>
              by_cases h : i.val < 134587
              case pos =>
                have hir : i = (134586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134586
              case neg =>
                have hir : i = (134587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134587
            case neg =>
              by_cases h : i.val < 134589
              case pos =>
                have hir : i = (134588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134588
              case neg =>
                have hir : i = (134589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134589
  case neg =>
    by_cases h : i.val < 134615
    case pos =>
      by_cases h : i.val < 134602
      case pos =>
        by_cases h : i.val < 134596
        case pos =>
          by_cases h : i.val < 134593
          case pos =>
            by_cases h : i.val < 134591
            case pos =>
              have hir : i = (134590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134590
            case neg =>
              by_cases h : i.val < 134592
              case pos =>
                have hir : i = (134591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134591
              case neg =>
                have hir : i = (134592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134592
          case neg =>
            by_cases h : i.val < 134594
            case pos =>
              have hir : i = (134593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134593
            case neg =>
              by_cases h : i.val < 134595
              case pos =>
                have hir : i = (134594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134594
              case neg =>
                have hir : i = (134595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134595
        case neg =>
          by_cases h : i.val < 134599
          case pos =>
            by_cases h : i.val < 134597
            case pos =>
              have hir : i = (134596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134596
            case neg =>
              by_cases h : i.val < 134598
              case pos =>
                have hir : i = (134597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134597
              case neg =>
                have hir : i = (134598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134598
          case neg =>
            by_cases h : i.val < 134600
            case pos =>
              have hir : i = (134599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134599
            case neg =>
              by_cases h : i.val < 134601
              case pos =>
                have hir : i = (134600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134600
              case neg =>
                have hir : i = (134601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134601
      case neg =>
        by_cases h : i.val < 134608
        case pos =>
          by_cases h : i.val < 134605
          case pos =>
            by_cases h : i.val < 134603
            case pos =>
              have hir : i = (134602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134602
            case neg =>
              by_cases h : i.val < 134604
              case pos =>
                have hir : i = (134603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134603
              case neg =>
                have hir : i = (134604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134604
          case neg =>
            by_cases h : i.val < 134606
            case pos =>
              have hir : i = (134605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134605
            case neg =>
              by_cases h : i.val < 134607
              case pos =>
                have hir : i = (134606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134606
              case neg =>
                have hir : i = (134607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134607
        case neg =>
          by_cases h : i.val < 134611
          case pos =>
            by_cases h : i.val < 134609
            case pos =>
              have hir : i = (134608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134608
            case neg =>
              by_cases h : i.val < 134610
              case pos =>
                have hir : i = (134609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134609
              case neg =>
                have hir : i = (134610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134610
          case neg =>
            by_cases h : i.val < 134613
            case pos =>
              by_cases h : i.val < 134612
              case pos =>
                have hir : i = (134611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134611
              case neg =>
                have hir : i = (134612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134612
            case neg =>
              by_cases h : i.val < 134614
              case pos =>
                have hir : i = (134613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134613
              case neg =>
                have hir : i = (134614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134614
    case neg =>
      by_cases h : i.val < 134627
      case pos =>
        by_cases h : i.val < 134621
        case pos =>
          by_cases h : i.val < 134618
          case pos =>
            by_cases h : i.val < 134616
            case pos =>
              have hir : i = (134615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134615
            case neg =>
              by_cases h : i.val < 134617
              case pos =>
                have hir : i = (134616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134616
              case neg =>
                have hir : i = (134617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134617
          case neg =>
            by_cases h : i.val < 134619
            case pos =>
              have hir : i = (134618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134618
            case neg =>
              by_cases h : i.val < 134620
              case pos =>
                have hir : i = (134619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134619
              case neg =>
                have hir : i = (134620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134620
        case neg =>
          by_cases h : i.val < 134624
          case pos =>
            by_cases h : i.val < 134622
            case pos =>
              have hir : i = (134621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134621
            case neg =>
              by_cases h : i.val < 134623
              case pos =>
                have hir : i = (134622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134622
              case neg =>
                have hir : i = (134623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134623
          case neg =>
            by_cases h : i.val < 134625
            case pos =>
              have hir : i = (134624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134624
            case neg =>
              by_cases h : i.val < 134626
              case pos =>
                have hir : i = (134625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134625
              case neg =>
                have hir : i = (134626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134626
      case neg =>
        by_cases h : i.val < 134633
        case pos =>
          by_cases h : i.val < 134630
          case pos =>
            by_cases h : i.val < 134628
            case pos =>
              have hir : i = (134627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134627
            case neg =>
              by_cases h : i.val < 134629
              case pos =>
                have hir : i = (134628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134628
              case neg =>
                have hir : i = (134629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134629
          case neg =>
            by_cases h : i.val < 134631
            case pos =>
              have hir : i = (134630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134630
            case neg =>
              by_cases h : i.val < 134632
              case pos =>
                have hir : i = (134631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134631
              case neg =>
                have hir : i = (134632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134632
        case neg =>
          by_cases h : i.val < 134636
          case pos =>
            by_cases h : i.val < 134634
            case pos =>
              have hir : i = (134633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_134633
            case neg =>
              by_cases h : i.val < 134635
              case pos =>
                have hir : i = (134634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134634
              case neg =>
                have hir : i = (134635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134635
          case neg =>
            by_cases h : i.val < 134638
            case pos =>
              by_cases h : i.val < 134637
              case pos =>
                have hir : i = (134636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134636
              case neg =>
                have hir : i = (134637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134637
            case neg =>
              by_cases h : i.val < 134639
              case pos =>
                have hir : i = (134638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134638
              case neg =>
                have hir : i = (134639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_134639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I009

end Elkies28.K28ScalarFactorization.Intervals
