import ScalarRows.H069
import ScalarRows.H070
import ScalarRows.H071
import ScalarRows.H072
import ScalarRows.H073
import ScalarRows.H074
import ScalarRows.H075
import ScalarRows.H076
import ScalarRows.H077
import ScalarRows.H078
import ScalarRows.H079

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [140640,140740). -/
theorem I070 (i : Fin 149155) (hlo : 140640 ≤ i.val) (hhi : i.val < 140740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 140690
  case pos =>
    by_cases h : i.val < 140665
    case pos =>
      by_cases h : i.val < 140652
      case pos =>
        by_cases h : i.val < 140646
        case pos =>
          by_cases h : i.val < 140643
          case pos =>
            by_cases h : i.val < 140641
            case pos =>
              have hir : i = (140640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140640
            case neg =>
              by_cases h : i.val < 140642
              case pos =>
                have hir : i = (140641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140641
              case neg =>
                have hir : i = (140642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140642
          case neg =>
            by_cases h : i.val < 140644
            case pos =>
              have hir : i = (140643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140643
            case neg =>
              by_cases h : i.val < 140645
              case pos =>
                have hir : i = (140644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140644
              case neg =>
                have hir : i = (140645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140645
        case neg =>
          by_cases h : i.val < 140649
          case pos =>
            by_cases h : i.val < 140647
            case pos =>
              have hir : i = (140646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140646
            case neg =>
              by_cases h : i.val < 140648
              case pos =>
                have hir : i = (140647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140647
              case neg =>
                have hir : i = (140648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140648
          case neg =>
            by_cases h : i.val < 140650
            case pos =>
              have hir : i = (140649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140649
            case neg =>
              by_cases h : i.val < 140651
              case pos =>
                have hir : i = (140650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140650
              case neg =>
                have hir : i = (140651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140651
      case neg =>
        by_cases h : i.val < 140658
        case pos =>
          by_cases h : i.val < 140655
          case pos =>
            by_cases h : i.val < 140653
            case pos =>
              have hir : i = (140652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140652
            case neg =>
              by_cases h : i.val < 140654
              case pos =>
                have hir : i = (140653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140653
              case neg =>
                have hir : i = (140654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140654
          case neg =>
            by_cases h : i.val < 140656
            case pos =>
              have hir : i = (140655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140655
            case neg =>
              by_cases h : i.val < 140657
              case pos =>
                have hir : i = (140656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140656
              case neg =>
                have hir : i = (140657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140657
        case neg =>
          by_cases h : i.val < 140661
          case pos =>
            by_cases h : i.val < 140659
            case pos =>
              have hir : i = (140658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140658
            case neg =>
              by_cases h : i.val < 140660
              case pos =>
                have hir : i = (140659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140659
              case neg =>
                have hir : i = (140660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140660
          case neg =>
            by_cases h : i.val < 140663
            case pos =>
              by_cases h : i.val < 140662
              case pos =>
                have hir : i = (140661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140661
              case neg =>
                have hir : i = (140662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140662
            case neg =>
              by_cases h : i.val < 140664
              case pos =>
                have hir : i = (140663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140663
              case neg =>
                have hir : i = (140664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140664
    case neg =>
      by_cases h : i.val < 140677
      case pos =>
        by_cases h : i.val < 140671
        case pos =>
          by_cases h : i.val < 140668
          case pos =>
            by_cases h : i.val < 140666
            case pos =>
              have hir : i = (140665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140665
            case neg =>
              by_cases h : i.val < 140667
              case pos =>
                have hir : i = (140666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140666
              case neg =>
                have hir : i = (140667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140667
          case neg =>
            by_cases h : i.val < 140669
            case pos =>
              have hir : i = (140668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140668
            case neg =>
              by_cases h : i.val < 140670
              case pos =>
                have hir : i = (140669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140669
              case neg =>
                have hir : i = (140670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140670
        case neg =>
          by_cases h : i.val < 140674
          case pos =>
            by_cases h : i.val < 140672
            case pos =>
              have hir : i = (140671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140671
            case neg =>
              by_cases h : i.val < 140673
              case pos =>
                have hir : i = (140672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140672
              case neg =>
                have hir : i = (140673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140673
          case neg =>
            by_cases h : i.val < 140675
            case pos =>
              have hir : i = (140674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140674
            case neg =>
              by_cases h : i.val < 140676
              case pos =>
                have hir : i = (140675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140675
              case neg =>
                have hir : i = (140676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140676
      case neg =>
        by_cases h : i.val < 140683
        case pos =>
          by_cases h : i.val < 140680
          case pos =>
            by_cases h : i.val < 140678
            case pos =>
              have hir : i = (140677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140677
            case neg =>
              by_cases h : i.val < 140679
              case pos =>
                have hir : i = (140678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140678
              case neg =>
                have hir : i = (140679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140679
          case neg =>
            by_cases h : i.val < 140681
            case pos =>
              have hir : i = (140680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140680
            case neg =>
              by_cases h : i.val < 140682
              case pos =>
                have hir : i = (140681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140681
              case neg =>
                have hir : i = (140682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140682
        case neg =>
          by_cases h : i.val < 140686
          case pos =>
            by_cases h : i.val < 140684
            case pos =>
              have hir : i = (140683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140683
            case neg =>
              by_cases h : i.val < 140685
              case pos =>
                have hir : i = (140684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140684
              case neg =>
                have hir : i = (140685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140685
          case neg =>
            by_cases h : i.val < 140688
            case pos =>
              by_cases h : i.val < 140687
              case pos =>
                have hir : i = (140686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140686
              case neg =>
                have hir : i = (140687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140687
            case neg =>
              by_cases h : i.val < 140689
              case pos =>
                have hir : i = (140688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140688
              case neg =>
                have hir : i = (140689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140689
  case neg =>
    by_cases h : i.val < 140715
    case pos =>
      by_cases h : i.val < 140702
      case pos =>
        by_cases h : i.val < 140696
        case pos =>
          by_cases h : i.val < 140693
          case pos =>
            by_cases h : i.val < 140691
            case pos =>
              have hir : i = (140690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140690
            case neg =>
              by_cases h : i.val < 140692
              case pos =>
                have hir : i = (140691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140691
              case neg =>
                have hir : i = (140692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140692
          case neg =>
            by_cases h : i.val < 140694
            case pos =>
              have hir : i = (140693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140693
            case neg =>
              by_cases h : i.val < 140695
              case pos =>
                have hir : i = (140694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140694
              case neg =>
                have hir : i = (140695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140695
        case neg =>
          by_cases h : i.val < 140699
          case pos =>
            by_cases h : i.val < 140697
            case pos =>
              have hir : i = (140696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140696
            case neg =>
              by_cases h : i.val < 140698
              case pos =>
                have hir : i = (140697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140697
              case neg =>
                have hir : i = (140698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140698
          case neg =>
            by_cases h : i.val < 140700
            case pos =>
              have hir : i = (140699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140699
            case neg =>
              by_cases h : i.val < 140701
              case pos =>
                have hir : i = (140700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140700
              case neg =>
                have hir : i = (140701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140701
      case neg =>
        by_cases h : i.val < 140708
        case pos =>
          by_cases h : i.val < 140705
          case pos =>
            by_cases h : i.val < 140703
            case pos =>
              have hir : i = (140702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140702
            case neg =>
              by_cases h : i.val < 140704
              case pos =>
                have hir : i = (140703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140703
              case neg =>
                have hir : i = (140704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140704
          case neg =>
            by_cases h : i.val < 140706
            case pos =>
              have hir : i = (140705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140705
            case neg =>
              by_cases h : i.val < 140707
              case pos =>
                have hir : i = (140706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140706
              case neg =>
                have hir : i = (140707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140707
        case neg =>
          by_cases h : i.val < 140711
          case pos =>
            by_cases h : i.val < 140709
            case pos =>
              have hir : i = (140708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140708
            case neg =>
              by_cases h : i.val < 140710
              case pos =>
                have hir : i = (140709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140709
              case neg =>
                have hir : i = (140710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140710
          case neg =>
            by_cases h : i.val < 140713
            case pos =>
              by_cases h : i.val < 140712
              case pos =>
                have hir : i = (140711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140711
              case neg =>
                have hir : i = (140712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140712
            case neg =>
              by_cases h : i.val < 140714
              case pos =>
                have hir : i = (140713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140713
              case neg =>
                have hir : i = (140714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140714
    case neg =>
      by_cases h : i.val < 140727
      case pos =>
        by_cases h : i.val < 140721
        case pos =>
          by_cases h : i.val < 140718
          case pos =>
            by_cases h : i.val < 140716
            case pos =>
              have hir : i = (140715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140715
            case neg =>
              by_cases h : i.val < 140717
              case pos =>
                have hir : i = (140716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140716
              case neg =>
                have hir : i = (140717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140717
          case neg =>
            by_cases h : i.val < 140719
            case pos =>
              have hir : i = (140718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140718
            case neg =>
              by_cases h : i.val < 140720
              case pos =>
                have hir : i = (140719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140719
              case neg =>
                have hir : i = (140720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140720
        case neg =>
          by_cases h : i.val < 140724
          case pos =>
            by_cases h : i.val < 140722
            case pos =>
              have hir : i = (140721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140721
            case neg =>
              by_cases h : i.val < 140723
              case pos =>
                have hir : i = (140722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140722
              case neg =>
                have hir : i = (140723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140723
          case neg =>
            by_cases h : i.val < 140725
            case pos =>
              have hir : i = (140724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140724
            case neg =>
              by_cases h : i.val < 140726
              case pos =>
                have hir : i = (140725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140725
              case neg =>
                have hir : i = (140726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140726
      case neg =>
        by_cases h : i.val < 140733
        case pos =>
          by_cases h : i.val < 140730
          case pos =>
            by_cases h : i.val < 140728
            case pos =>
              have hir : i = (140727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140727
            case neg =>
              by_cases h : i.val < 140729
              case pos =>
                have hir : i = (140728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140728
              case neg =>
                have hir : i = (140729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140729
          case neg =>
            by_cases h : i.val < 140731
            case pos =>
              have hir : i = (140730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140730
            case neg =>
              by_cases h : i.val < 140732
              case pos =>
                have hir : i = (140731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140731
              case neg =>
                have hir : i = (140732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140732
        case neg =>
          by_cases h : i.val < 140736
          case pos =>
            by_cases h : i.val < 140734
            case pos =>
              have hir : i = (140733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140733
            case neg =>
              by_cases h : i.val < 140735
              case pos =>
                have hir : i = (140734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140734
              case neg =>
                have hir : i = (140735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140735
          case neg =>
            by_cases h : i.val < 140738
            case pos =>
              by_cases h : i.val < 140737
              case pos =>
                have hir : i = (140736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140736
              case neg =>
                have hir : i = (140737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140737
            case neg =>
              by_cases h : i.val < 140739
              case pos =>
                have hir : i = (140738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140738
              case neg =>
                have hir : i = (140739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I070

/-- The complete scalar relation interval [140740,140840). -/
theorem I071 (i : Fin 149155) (hlo : 140740 ≤ i.val) (hhi : i.val < 140840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 140790
  case pos =>
    by_cases h : i.val < 140765
    case pos =>
      by_cases h : i.val < 140752
      case pos =>
        by_cases h : i.val < 140746
        case pos =>
          by_cases h : i.val < 140743
          case pos =>
            by_cases h : i.val < 140741
            case pos =>
              have hir : i = (140740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140740
            case neg =>
              by_cases h : i.val < 140742
              case pos =>
                have hir : i = (140741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140741
              case neg =>
                have hir : i = (140742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140742
          case neg =>
            by_cases h : i.val < 140744
            case pos =>
              have hir : i = (140743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140743
            case neg =>
              by_cases h : i.val < 140745
              case pos =>
                have hir : i = (140744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140744
              case neg =>
                have hir : i = (140745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140745
        case neg =>
          by_cases h : i.val < 140749
          case pos =>
            by_cases h : i.val < 140747
            case pos =>
              have hir : i = (140746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140746
            case neg =>
              by_cases h : i.val < 140748
              case pos =>
                have hir : i = (140747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140747
              case neg =>
                have hir : i = (140748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140748
          case neg =>
            by_cases h : i.val < 140750
            case pos =>
              have hir : i = (140749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140749
            case neg =>
              by_cases h : i.val < 140751
              case pos =>
                have hir : i = (140750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140750
              case neg =>
                have hir : i = (140751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140751
      case neg =>
        by_cases h : i.val < 140758
        case pos =>
          by_cases h : i.val < 140755
          case pos =>
            by_cases h : i.val < 140753
            case pos =>
              have hir : i = (140752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140752
            case neg =>
              by_cases h : i.val < 140754
              case pos =>
                have hir : i = (140753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140753
              case neg =>
                have hir : i = (140754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140754
          case neg =>
            by_cases h : i.val < 140756
            case pos =>
              have hir : i = (140755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140755
            case neg =>
              by_cases h : i.val < 140757
              case pos =>
                have hir : i = (140756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140756
              case neg =>
                have hir : i = (140757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140757
        case neg =>
          by_cases h : i.val < 140761
          case pos =>
            by_cases h : i.val < 140759
            case pos =>
              have hir : i = (140758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140758
            case neg =>
              by_cases h : i.val < 140760
              case pos =>
                have hir : i = (140759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140759
              case neg =>
                have hir : i = (140760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140760
          case neg =>
            by_cases h : i.val < 140763
            case pos =>
              by_cases h : i.val < 140762
              case pos =>
                have hir : i = (140761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140761
              case neg =>
                have hir : i = (140762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140762
            case neg =>
              by_cases h : i.val < 140764
              case pos =>
                have hir : i = (140763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140763
              case neg =>
                have hir : i = (140764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140764
    case neg =>
      by_cases h : i.val < 140777
      case pos =>
        by_cases h : i.val < 140771
        case pos =>
          by_cases h : i.val < 140768
          case pos =>
            by_cases h : i.val < 140766
            case pos =>
              have hir : i = (140765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140765
            case neg =>
              by_cases h : i.val < 140767
              case pos =>
                have hir : i = (140766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140766
              case neg =>
                have hir : i = (140767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140767
          case neg =>
            by_cases h : i.val < 140769
            case pos =>
              have hir : i = (140768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140768
            case neg =>
              by_cases h : i.val < 140770
              case pos =>
                have hir : i = (140769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140769
              case neg =>
                have hir : i = (140770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140770
        case neg =>
          by_cases h : i.val < 140774
          case pos =>
            by_cases h : i.val < 140772
            case pos =>
              have hir : i = (140771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140771
            case neg =>
              by_cases h : i.val < 140773
              case pos =>
                have hir : i = (140772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140772
              case neg =>
                have hir : i = (140773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140773
          case neg =>
            by_cases h : i.val < 140775
            case pos =>
              have hir : i = (140774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140774
            case neg =>
              by_cases h : i.val < 140776
              case pos =>
                have hir : i = (140775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140775
              case neg =>
                have hir : i = (140776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140776
      case neg =>
        by_cases h : i.val < 140783
        case pos =>
          by_cases h : i.val < 140780
          case pos =>
            by_cases h : i.val < 140778
            case pos =>
              have hir : i = (140777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140777
            case neg =>
              by_cases h : i.val < 140779
              case pos =>
                have hir : i = (140778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140778
              case neg =>
                have hir : i = (140779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140779
          case neg =>
            by_cases h : i.val < 140781
            case pos =>
              have hir : i = (140780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140780
            case neg =>
              by_cases h : i.val < 140782
              case pos =>
                have hir : i = (140781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140781
              case neg =>
                have hir : i = (140782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140782
        case neg =>
          by_cases h : i.val < 140786
          case pos =>
            by_cases h : i.val < 140784
            case pos =>
              have hir : i = (140783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140783
            case neg =>
              by_cases h : i.val < 140785
              case pos =>
                have hir : i = (140784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140784
              case neg =>
                have hir : i = (140785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140785
          case neg =>
            by_cases h : i.val < 140788
            case pos =>
              by_cases h : i.val < 140787
              case pos =>
                have hir : i = (140786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140786
              case neg =>
                have hir : i = (140787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140787
            case neg =>
              by_cases h : i.val < 140789
              case pos =>
                have hir : i = (140788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140788
              case neg =>
                have hir : i = (140789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140789
  case neg =>
    by_cases h : i.val < 140815
    case pos =>
      by_cases h : i.val < 140802
      case pos =>
        by_cases h : i.val < 140796
        case pos =>
          by_cases h : i.val < 140793
          case pos =>
            by_cases h : i.val < 140791
            case pos =>
              have hir : i = (140790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140790
            case neg =>
              by_cases h : i.val < 140792
              case pos =>
                have hir : i = (140791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140791
              case neg =>
                have hir : i = (140792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140792
          case neg =>
            by_cases h : i.val < 140794
            case pos =>
              have hir : i = (140793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140793
            case neg =>
              by_cases h : i.val < 140795
              case pos =>
                have hir : i = (140794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140794
              case neg =>
                have hir : i = (140795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140795
        case neg =>
          by_cases h : i.val < 140799
          case pos =>
            by_cases h : i.val < 140797
            case pos =>
              have hir : i = (140796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140796
            case neg =>
              by_cases h : i.val < 140798
              case pos =>
                have hir : i = (140797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140797
              case neg =>
                have hir : i = (140798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140798
          case neg =>
            by_cases h : i.val < 140800
            case pos =>
              have hir : i = (140799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140799
            case neg =>
              by_cases h : i.val < 140801
              case pos =>
                have hir : i = (140800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140800
              case neg =>
                have hir : i = (140801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140801
      case neg =>
        by_cases h : i.val < 140808
        case pos =>
          by_cases h : i.val < 140805
          case pos =>
            by_cases h : i.val < 140803
            case pos =>
              have hir : i = (140802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140802
            case neg =>
              by_cases h : i.val < 140804
              case pos =>
                have hir : i = (140803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140803
              case neg =>
                have hir : i = (140804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140804
          case neg =>
            by_cases h : i.val < 140806
            case pos =>
              have hir : i = (140805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140805
            case neg =>
              by_cases h : i.val < 140807
              case pos =>
                have hir : i = (140806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140806
              case neg =>
                have hir : i = (140807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140807
        case neg =>
          by_cases h : i.val < 140811
          case pos =>
            by_cases h : i.val < 140809
            case pos =>
              have hir : i = (140808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140808
            case neg =>
              by_cases h : i.val < 140810
              case pos =>
                have hir : i = (140809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140809
              case neg =>
                have hir : i = (140810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140810
          case neg =>
            by_cases h : i.val < 140813
            case pos =>
              by_cases h : i.val < 140812
              case pos =>
                have hir : i = (140811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140811
              case neg =>
                have hir : i = (140812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140812
            case neg =>
              by_cases h : i.val < 140814
              case pos =>
                have hir : i = (140813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140813
              case neg =>
                have hir : i = (140814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140814
    case neg =>
      by_cases h : i.val < 140827
      case pos =>
        by_cases h : i.val < 140821
        case pos =>
          by_cases h : i.val < 140818
          case pos =>
            by_cases h : i.val < 140816
            case pos =>
              have hir : i = (140815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140815
            case neg =>
              by_cases h : i.val < 140817
              case pos =>
                have hir : i = (140816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140816
              case neg =>
                have hir : i = (140817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140817
          case neg =>
            by_cases h : i.val < 140819
            case pos =>
              have hir : i = (140818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140818
            case neg =>
              by_cases h : i.val < 140820
              case pos =>
                have hir : i = (140819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140819
              case neg =>
                have hir : i = (140820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140820
        case neg =>
          by_cases h : i.val < 140824
          case pos =>
            by_cases h : i.val < 140822
            case pos =>
              have hir : i = (140821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140821
            case neg =>
              by_cases h : i.val < 140823
              case pos =>
                have hir : i = (140822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140822
              case neg =>
                have hir : i = (140823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140823
          case neg =>
            by_cases h : i.val < 140825
            case pos =>
              have hir : i = (140824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140824
            case neg =>
              by_cases h : i.val < 140826
              case pos =>
                have hir : i = (140825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140825
              case neg =>
                have hir : i = (140826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140826
      case neg =>
        by_cases h : i.val < 140833
        case pos =>
          by_cases h : i.val < 140830
          case pos =>
            by_cases h : i.val < 140828
            case pos =>
              have hir : i = (140827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140827
            case neg =>
              by_cases h : i.val < 140829
              case pos =>
                have hir : i = (140828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140828
              case neg =>
                have hir : i = (140829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140829
          case neg =>
            by_cases h : i.val < 140831
            case pos =>
              have hir : i = (140830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140830
            case neg =>
              by_cases h : i.val < 140832
              case pos =>
                have hir : i = (140831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140831
              case neg =>
                have hir : i = (140832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140832
        case neg =>
          by_cases h : i.val < 140836
          case pos =>
            by_cases h : i.val < 140834
            case pos =>
              have hir : i = (140833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140833
            case neg =>
              by_cases h : i.val < 140835
              case pos =>
                have hir : i = (140834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140834
              case neg =>
                have hir : i = (140835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140835
          case neg =>
            by_cases h : i.val < 140838
            case pos =>
              by_cases h : i.val < 140837
              case pos =>
                have hir : i = (140836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140836
              case neg =>
                have hir : i = (140837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140837
            case neg =>
              by_cases h : i.val < 140839
              case pos =>
                have hir : i = (140838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140838
              case neg =>
                have hir : i = (140839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I071

/-- The complete scalar relation interval [140840,140940). -/
theorem I072 (i : Fin 149155) (hlo : 140840 ≤ i.val) (hhi : i.val < 140940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 140890
  case pos =>
    by_cases h : i.val < 140865
    case pos =>
      by_cases h : i.val < 140852
      case pos =>
        by_cases h : i.val < 140846
        case pos =>
          by_cases h : i.val < 140843
          case pos =>
            by_cases h : i.val < 140841
            case pos =>
              have hir : i = (140840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140840
            case neg =>
              by_cases h : i.val < 140842
              case pos =>
                have hir : i = (140841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140841
              case neg =>
                have hir : i = (140842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140842
          case neg =>
            by_cases h : i.val < 140844
            case pos =>
              have hir : i = (140843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140843
            case neg =>
              by_cases h : i.val < 140845
              case pos =>
                have hir : i = (140844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140844
              case neg =>
                have hir : i = (140845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140845
        case neg =>
          by_cases h : i.val < 140849
          case pos =>
            by_cases h : i.val < 140847
            case pos =>
              have hir : i = (140846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140846
            case neg =>
              by_cases h : i.val < 140848
              case pos =>
                have hir : i = (140847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140847
              case neg =>
                have hir : i = (140848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140848
          case neg =>
            by_cases h : i.val < 140850
            case pos =>
              have hir : i = (140849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140849
            case neg =>
              by_cases h : i.val < 140851
              case pos =>
                have hir : i = (140850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140850
              case neg =>
                have hir : i = (140851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140851
      case neg =>
        by_cases h : i.val < 140858
        case pos =>
          by_cases h : i.val < 140855
          case pos =>
            by_cases h : i.val < 140853
            case pos =>
              have hir : i = (140852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140852
            case neg =>
              by_cases h : i.val < 140854
              case pos =>
                have hir : i = (140853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140853
              case neg =>
                have hir : i = (140854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140854
          case neg =>
            by_cases h : i.val < 140856
            case pos =>
              have hir : i = (140855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140855
            case neg =>
              by_cases h : i.val < 140857
              case pos =>
                have hir : i = (140856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140856
              case neg =>
                have hir : i = (140857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140857
        case neg =>
          by_cases h : i.val < 140861
          case pos =>
            by_cases h : i.val < 140859
            case pos =>
              have hir : i = (140858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140858
            case neg =>
              by_cases h : i.val < 140860
              case pos =>
                have hir : i = (140859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140859
              case neg =>
                have hir : i = (140860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140860
          case neg =>
            by_cases h : i.val < 140863
            case pos =>
              by_cases h : i.val < 140862
              case pos =>
                have hir : i = (140861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140861
              case neg =>
                have hir : i = (140862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140862
            case neg =>
              by_cases h : i.val < 140864
              case pos =>
                have hir : i = (140863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140863
              case neg =>
                have hir : i = (140864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140864
    case neg =>
      by_cases h : i.val < 140877
      case pos =>
        by_cases h : i.val < 140871
        case pos =>
          by_cases h : i.val < 140868
          case pos =>
            by_cases h : i.val < 140866
            case pos =>
              have hir : i = (140865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140865
            case neg =>
              by_cases h : i.val < 140867
              case pos =>
                have hir : i = (140866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140866
              case neg =>
                have hir : i = (140867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140867
          case neg =>
            by_cases h : i.val < 140869
            case pos =>
              have hir : i = (140868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140868
            case neg =>
              by_cases h : i.val < 140870
              case pos =>
                have hir : i = (140869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140869
              case neg =>
                have hir : i = (140870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140870
        case neg =>
          by_cases h : i.val < 140874
          case pos =>
            by_cases h : i.val < 140872
            case pos =>
              have hir : i = (140871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140871
            case neg =>
              by_cases h : i.val < 140873
              case pos =>
                have hir : i = (140872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140872
              case neg =>
                have hir : i = (140873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140873
          case neg =>
            by_cases h : i.val < 140875
            case pos =>
              have hir : i = (140874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140874
            case neg =>
              by_cases h : i.val < 140876
              case pos =>
                have hir : i = (140875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140875
              case neg =>
                have hir : i = (140876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140876
      case neg =>
        by_cases h : i.val < 140883
        case pos =>
          by_cases h : i.val < 140880
          case pos =>
            by_cases h : i.val < 140878
            case pos =>
              have hir : i = (140877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140877
            case neg =>
              by_cases h : i.val < 140879
              case pos =>
                have hir : i = (140878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140878
              case neg =>
                have hir : i = (140879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140879
          case neg =>
            by_cases h : i.val < 140881
            case pos =>
              have hir : i = (140880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140880
            case neg =>
              by_cases h : i.val < 140882
              case pos =>
                have hir : i = (140881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140881
              case neg =>
                have hir : i = (140882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140882
        case neg =>
          by_cases h : i.val < 140886
          case pos =>
            by_cases h : i.val < 140884
            case pos =>
              have hir : i = (140883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140883
            case neg =>
              by_cases h : i.val < 140885
              case pos =>
                have hir : i = (140884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140884
              case neg =>
                have hir : i = (140885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140885
          case neg =>
            by_cases h : i.val < 140888
            case pos =>
              by_cases h : i.val < 140887
              case pos =>
                have hir : i = (140886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140886
              case neg =>
                have hir : i = (140887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140887
            case neg =>
              by_cases h : i.val < 140889
              case pos =>
                have hir : i = (140888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140888
              case neg =>
                have hir : i = (140889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140889
  case neg =>
    by_cases h : i.val < 140915
    case pos =>
      by_cases h : i.val < 140902
      case pos =>
        by_cases h : i.val < 140896
        case pos =>
          by_cases h : i.val < 140893
          case pos =>
            by_cases h : i.val < 140891
            case pos =>
              have hir : i = (140890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140890
            case neg =>
              by_cases h : i.val < 140892
              case pos =>
                have hir : i = (140891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140891
              case neg =>
                have hir : i = (140892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140892
          case neg =>
            by_cases h : i.val < 140894
            case pos =>
              have hir : i = (140893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140893
            case neg =>
              by_cases h : i.val < 140895
              case pos =>
                have hir : i = (140894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140894
              case neg =>
                have hir : i = (140895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140895
        case neg =>
          by_cases h : i.val < 140899
          case pos =>
            by_cases h : i.val < 140897
            case pos =>
              have hir : i = (140896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140896
            case neg =>
              by_cases h : i.val < 140898
              case pos =>
                have hir : i = (140897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140897
              case neg =>
                have hir : i = (140898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140898
          case neg =>
            by_cases h : i.val < 140900
            case pos =>
              have hir : i = (140899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140899
            case neg =>
              by_cases h : i.val < 140901
              case pos =>
                have hir : i = (140900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140900
              case neg =>
                have hir : i = (140901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140901
      case neg =>
        by_cases h : i.val < 140908
        case pos =>
          by_cases h : i.val < 140905
          case pos =>
            by_cases h : i.val < 140903
            case pos =>
              have hir : i = (140902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140902
            case neg =>
              by_cases h : i.val < 140904
              case pos =>
                have hir : i = (140903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140903
              case neg =>
                have hir : i = (140904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140904
          case neg =>
            by_cases h : i.val < 140906
            case pos =>
              have hir : i = (140905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140905
            case neg =>
              by_cases h : i.val < 140907
              case pos =>
                have hir : i = (140906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140906
              case neg =>
                have hir : i = (140907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140907
        case neg =>
          by_cases h : i.val < 140911
          case pos =>
            by_cases h : i.val < 140909
            case pos =>
              have hir : i = (140908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140908
            case neg =>
              by_cases h : i.val < 140910
              case pos =>
                have hir : i = (140909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140909
              case neg =>
                have hir : i = (140910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140910
          case neg =>
            by_cases h : i.val < 140913
            case pos =>
              by_cases h : i.val < 140912
              case pos =>
                have hir : i = (140911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140911
              case neg =>
                have hir : i = (140912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140912
            case neg =>
              by_cases h : i.val < 140914
              case pos =>
                have hir : i = (140913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140913
              case neg =>
                have hir : i = (140914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140914
    case neg =>
      by_cases h : i.val < 140927
      case pos =>
        by_cases h : i.val < 140921
        case pos =>
          by_cases h : i.val < 140918
          case pos =>
            by_cases h : i.val < 140916
            case pos =>
              have hir : i = (140915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140915
            case neg =>
              by_cases h : i.val < 140917
              case pos =>
                have hir : i = (140916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140916
              case neg =>
                have hir : i = (140917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140917
          case neg =>
            by_cases h : i.val < 140919
            case pos =>
              have hir : i = (140918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140918
            case neg =>
              by_cases h : i.val < 140920
              case pos =>
                have hir : i = (140919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140919
              case neg =>
                have hir : i = (140920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140920
        case neg =>
          by_cases h : i.val < 140924
          case pos =>
            by_cases h : i.val < 140922
            case pos =>
              have hir : i = (140921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140921
            case neg =>
              by_cases h : i.val < 140923
              case pos =>
                have hir : i = (140922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140922
              case neg =>
                have hir : i = (140923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140923
          case neg =>
            by_cases h : i.val < 140925
            case pos =>
              have hir : i = (140924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140924
            case neg =>
              by_cases h : i.val < 140926
              case pos =>
                have hir : i = (140925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140925
              case neg =>
                have hir : i = (140926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140926
      case neg =>
        by_cases h : i.val < 140933
        case pos =>
          by_cases h : i.val < 140930
          case pos =>
            by_cases h : i.val < 140928
            case pos =>
              have hir : i = (140927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140927
            case neg =>
              by_cases h : i.val < 140929
              case pos =>
                have hir : i = (140928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140928
              case neg =>
                have hir : i = (140929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140929
          case neg =>
            by_cases h : i.val < 140931
            case pos =>
              have hir : i = (140930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140930
            case neg =>
              by_cases h : i.val < 140932
              case pos =>
                have hir : i = (140931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140931
              case neg =>
                have hir : i = (140932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140932
        case neg =>
          by_cases h : i.val < 140936
          case pos =>
            by_cases h : i.val < 140934
            case pos =>
              have hir : i = (140933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140933
            case neg =>
              by_cases h : i.val < 140935
              case pos =>
                have hir : i = (140934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140934
              case neg =>
                have hir : i = (140935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140935
          case neg =>
            by_cases h : i.val < 140938
            case pos =>
              by_cases h : i.val < 140937
              case pos =>
                have hir : i = (140936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140936
              case neg =>
                have hir : i = (140937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140937
            case neg =>
              by_cases h : i.val < 140939
              case pos =>
                have hir : i = (140938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140938
              case neg =>
                have hir : i = (140939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I072

/-- The complete scalar relation interval [140940,141040). -/
theorem I073 (i : Fin 149155) (hlo : 140940 ≤ i.val) (hhi : i.val < 141040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 140990
  case pos =>
    by_cases h : i.val < 140965
    case pos =>
      by_cases h : i.val < 140952
      case pos =>
        by_cases h : i.val < 140946
        case pos =>
          by_cases h : i.val < 140943
          case pos =>
            by_cases h : i.val < 140941
            case pos =>
              have hir : i = (140940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140940
            case neg =>
              by_cases h : i.val < 140942
              case pos =>
                have hir : i = (140941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140941
              case neg =>
                have hir : i = (140942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140942
          case neg =>
            by_cases h : i.val < 140944
            case pos =>
              have hir : i = (140943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140943
            case neg =>
              by_cases h : i.val < 140945
              case pos =>
                have hir : i = (140944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140944
              case neg =>
                have hir : i = (140945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140945
        case neg =>
          by_cases h : i.val < 140949
          case pos =>
            by_cases h : i.val < 140947
            case pos =>
              have hir : i = (140946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140946
            case neg =>
              by_cases h : i.val < 140948
              case pos =>
                have hir : i = (140947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140947
              case neg =>
                have hir : i = (140948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140948
          case neg =>
            by_cases h : i.val < 140950
            case pos =>
              have hir : i = (140949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140949
            case neg =>
              by_cases h : i.val < 140951
              case pos =>
                have hir : i = (140950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140950
              case neg =>
                have hir : i = (140951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140951
      case neg =>
        by_cases h : i.val < 140958
        case pos =>
          by_cases h : i.val < 140955
          case pos =>
            by_cases h : i.val < 140953
            case pos =>
              have hir : i = (140952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140952
            case neg =>
              by_cases h : i.val < 140954
              case pos =>
                have hir : i = (140953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140953
              case neg =>
                have hir : i = (140954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140954
          case neg =>
            by_cases h : i.val < 140956
            case pos =>
              have hir : i = (140955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140955
            case neg =>
              by_cases h : i.val < 140957
              case pos =>
                have hir : i = (140956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140956
              case neg =>
                have hir : i = (140957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140957
        case neg =>
          by_cases h : i.val < 140961
          case pos =>
            by_cases h : i.val < 140959
            case pos =>
              have hir : i = (140958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140958
            case neg =>
              by_cases h : i.val < 140960
              case pos =>
                have hir : i = (140959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140959
              case neg =>
                have hir : i = (140960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140960
          case neg =>
            by_cases h : i.val < 140963
            case pos =>
              by_cases h : i.val < 140962
              case pos =>
                have hir : i = (140961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140961
              case neg =>
                have hir : i = (140962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140962
            case neg =>
              by_cases h : i.val < 140964
              case pos =>
                have hir : i = (140963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140963
              case neg =>
                have hir : i = (140964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140964
    case neg =>
      by_cases h : i.val < 140977
      case pos =>
        by_cases h : i.val < 140971
        case pos =>
          by_cases h : i.val < 140968
          case pos =>
            by_cases h : i.val < 140966
            case pos =>
              have hir : i = (140965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140965
            case neg =>
              by_cases h : i.val < 140967
              case pos =>
                have hir : i = (140966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140966
              case neg =>
                have hir : i = (140967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140967
          case neg =>
            by_cases h : i.val < 140969
            case pos =>
              have hir : i = (140968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140968
            case neg =>
              by_cases h : i.val < 140970
              case pos =>
                have hir : i = (140969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140969
              case neg =>
                have hir : i = (140970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140970
        case neg =>
          by_cases h : i.val < 140974
          case pos =>
            by_cases h : i.val < 140972
            case pos =>
              have hir : i = (140971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140971
            case neg =>
              by_cases h : i.val < 140973
              case pos =>
                have hir : i = (140972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140972
              case neg =>
                have hir : i = (140973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140973
          case neg =>
            by_cases h : i.val < 140975
            case pos =>
              have hir : i = (140974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140974
            case neg =>
              by_cases h : i.val < 140976
              case pos =>
                have hir : i = (140975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140975
              case neg =>
                have hir : i = (140976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140976
      case neg =>
        by_cases h : i.val < 140983
        case pos =>
          by_cases h : i.val < 140980
          case pos =>
            by_cases h : i.val < 140978
            case pos =>
              have hir : i = (140977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140977
            case neg =>
              by_cases h : i.val < 140979
              case pos =>
                have hir : i = (140978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140978
              case neg =>
                have hir : i = (140979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140979
          case neg =>
            by_cases h : i.val < 140981
            case pos =>
              have hir : i = (140980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140980
            case neg =>
              by_cases h : i.val < 140982
              case pos =>
                have hir : i = (140981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140981
              case neg =>
                have hir : i = (140982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140982
        case neg =>
          by_cases h : i.val < 140986
          case pos =>
            by_cases h : i.val < 140984
            case pos =>
              have hir : i = (140983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140983
            case neg =>
              by_cases h : i.val < 140985
              case pos =>
                have hir : i = (140984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140984
              case neg =>
                have hir : i = (140985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140985
          case neg =>
            by_cases h : i.val < 140988
            case pos =>
              by_cases h : i.val < 140987
              case pos =>
                have hir : i = (140986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140986
              case neg =>
                have hir : i = (140987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140987
            case neg =>
              by_cases h : i.val < 140989
              case pos =>
                have hir : i = (140988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140988
              case neg =>
                have hir : i = (140989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140989
  case neg =>
    by_cases h : i.val < 141015
    case pos =>
      by_cases h : i.val < 141002
      case pos =>
        by_cases h : i.val < 140996
        case pos =>
          by_cases h : i.val < 140993
          case pos =>
            by_cases h : i.val < 140991
            case pos =>
              have hir : i = (140990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140990
            case neg =>
              by_cases h : i.val < 140992
              case pos =>
                have hir : i = (140991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140991
              case neg =>
                have hir : i = (140992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140992
          case neg =>
            by_cases h : i.val < 140994
            case pos =>
              have hir : i = (140993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140993
            case neg =>
              by_cases h : i.val < 140995
              case pos =>
                have hir : i = (140994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140994
              case neg =>
                have hir : i = (140995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140995
        case neg =>
          by_cases h : i.val < 140999
          case pos =>
            by_cases h : i.val < 140997
            case pos =>
              have hir : i = (140996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140996
            case neg =>
              by_cases h : i.val < 140998
              case pos =>
                have hir : i = (140997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140997
              case neg =>
                have hir : i = (140998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_140998
          case neg =>
            by_cases h : i.val < 141000
            case pos =>
              have hir : i = (140999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_140999
            case neg =>
              by_cases h : i.val < 141001
              case pos =>
                have hir : i = (141000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141000
              case neg =>
                have hir : i = (141001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141001
      case neg =>
        by_cases h : i.val < 141008
        case pos =>
          by_cases h : i.val < 141005
          case pos =>
            by_cases h : i.val < 141003
            case pos =>
              have hir : i = (141002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141002
            case neg =>
              by_cases h : i.val < 141004
              case pos =>
                have hir : i = (141003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141003
              case neg =>
                have hir : i = (141004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141004
          case neg =>
            by_cases h : i.val < 141006
            case pos =>
              have hir : i = (141005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141005
            case neg =>
              by_cases h : i.val < 141007
              case pos =>
                have hir : i = (141006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141006
              case neg =>
                have hir : i = (141007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141007
        case neg =>
          by_cases h : i.val < 141011
          case pos =>
            by_cases h : i.val < 141009
            case pos =>
              have hir : i = (141008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141008
            case neg =>
              by_cases h : i.val < 141010
              case pos =>
                have hir : i = (141009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141009
              case neg =>
                have hir : i = (141010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141010
          case neg =>
            by_cases h : i.val < 141013
            case pos =>
              by_cases h : i.val < 141012
              case pos =>
                have hir : i = (141011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141011
              case neg =>
                have hir : i = (141012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141012
            case neg =>
              by_cases h : i.val < 141014
              case pos =>
                have hir : i = (141013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141013
              case neg =>
                have hir : i = (141014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141014
    case neg =>
      by_cases h : i.val < 141027
      case pos =>
        by_cases h : i.val < 141021
        case pos =>
          by_cases h : i.val < 141018
          case pos =>
            by_cases h : i.val < 141016
            case pos =>
              have hir : i = (141015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141015
            case neg =>
              by_cases h : i.val < 141017
              case pos =>
                have hir : i = (141016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141016
              case neg =>
                have hir : i = (141017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141017
          case neg =>
            by_cases h : i.val < 141019
            case pos =>
              have hir : i = (141018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141018
            case neg =>
              by_cases h : i.val < 141020
              case pos =>
                have hir : i = (141019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141019
              case neg =>
                have hir : i = (141020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141020
        case neg =>
          by_cases h : i.val < 141024
          case pos =>
            by_cases h : i.val < 141022
            case pos =>
              have hir : i = (141021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141021
            case neg =>
              by_cases h : i.val < 141023
              case pos =>
                have hir : i = (141022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141022
              case neg =>
                have hir : i = (141023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141023
          case neg =>
            by_cases h : i.val < 141025
            case pos =>
              have hir : i = (141024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141024
            case neg =>
              by_cases h : i.val < 141026
              case pos =>
                have hir : i = (141025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141025
              case neg =>
                have hir : i = (141026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141026
      case neg =>
        by_cases h : i.val < 141033
        case pos =>
          by_cases h : i.val < 141030
          case pos =>
            by_cases h : i.val < 141028
            case pos =>
              have hir : i = (141027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141027
            case neg =>
              by_cases h : i.val < 141029
              case pos =>
                have hir : i = (141028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141028
              case neg =>
                have hir : i = (141029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141029
          case neg =>
            by_cases h : i.val < 141031
            case pos =>
              have hir : i = (141030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141030
            case neg =>
              by_cases h : i.val < 141032
              case pos =>
                have hir : i = (141031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141031
              case neg =>
                have hir : i = (141032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141032
        case neg =>
          by_cases h : i.val < 141036
          case pos =>
            by_cases h : i.val < 141034
            case pos =>
              have hir : i = (141033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141033
            case neg =>
              by_cases h : i.val < 141035
              case pos =>
                have hir : i = (141034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141034
              case neg =>
                have hir : i = (141035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141035
          case neg =>
            by_cases h : i.val < 141038
            case pos =>
              by_cases h : i.val < 141037
              case pos =>
                have hir : i = (141036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141036
              case neg =>
                have hir : i = (141037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141037
            case neg =>
              by_cases h : i.val < 141039
              case pos =>
                have hir : i = (141038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141038
              case neg =>
                have hir : i = (141039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I073

/-- The complete scalar relation interval [141040,141140). -/
theorem I074 (i : Fin 149155) (hlo : 141040 ≤ i.val) (hhi : i.val < 141140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 141090
  case pos =>
    by_cases h : i.val < 141065
    case pos =>
      by_cases h : i.val < 141052
      case pos =>
        by_cases h : i.val < 141046
        case pos =>
          by_cases h : i.val < 141043
          case pos =>
            by_cases h : i.val < 141041
            case pos =>
              have hir : i = (141040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141040
            case neg =>
              by_cases h : i.val < 141042
              case pos =>
                have hir : i = (141041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141041
              case neg =>
                have hir : i = (141042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141042
          case neg =>
            by_cases h : i.val < 141044
            case pos =>
              have hir : i = (141043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141043
            case neg =>
              by_cases h : i.val < 141045
              case pos =>
                have hir : i = (141044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141044
              case neg =>
                have hir : i = (141045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141045
        case neg =>
          by_cases h : i.val < 141049
          case pos =>
            by_cases h : i.val < 141047
            case pos =>
              have hir : i = (141046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141046
            case neg =>
              by_cases h : i.val < 141048
              case pos =>
                have hir : i = (141047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141047
              case neg =>
                have hir : i = (141048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141048
          case neg =>
            by_cases h : i.val < 141050
            case pos =>
              have hir : i = (141049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141049
            case neg =>
              by_cases h : i.val < 141051
              case pos =>
                have hir : i = (141050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141050
              case neg =>
                have hir : i = (141051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141051
      case neg =>
        by_cases h : i.val < 141058
        case pos =>
          by_cases h : i.val < 141055
          case pos =>
            by_cases h : i.val < 141053
            case pos =>
              have hir : i = (141052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141052
            case neg =>
              by_cases h : i.val < 141054
              case pos =>
                have hir : i = (141053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141053
              case neg =>
                have hir : i = (141054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141054
          case neg =>
            by_cases h : i.val < 141056
            case pos =>
              have hir : i = (141055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141055
            case neg =>
              by_cases h : i.val < 141057
              case pos =>
                have hir : i = (141056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141056
              case neg =>
                have hir : i = (141057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141057
        case neg =>
          by_cases h : i.val < 141061
          case pos =>
            by_cases h : i.val < 141059
            case pos =>
              have hir : i = (141058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141058
            case neg =>
              by_cases h : i.val < 141060
              case pos =>
                have hir : i = (141059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141059
              case neg =>
                have hir : i = (141060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141060
          case neg =>
            by_cases h : i.val < 141063
            case pos =>
              by_cases h : i.val < 141062
              case pos =>
                have hir : i = (141061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141061
              case neg =>
                have hir : i = (141062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141062
            case neg =>
              by_cases h : i.val < 141064
              case pos =>
                have hir : i = (141063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141063
              case neg =>
                have hir : i = (141064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141064
    case neg =>
      by_cases h : i.val < 141077
      case pos =>
        by_cases h : i.val < 141071
        case pos =>
          by_cases h : i.val < 141068
          case pos =>
            by_cases h : i.val < 141066
            case pos =>
              have hir : i = (141065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141065
            case neg =>
              by_cases h : i.val < 141067
              case pos =>
                have hir : i = (141066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141066
              case neg =>
                have hir : i = (141067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141067
          case neg =>
            by_cases h : i.val < 141069
            case pos =>
              have hir : i = (141068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141068
            case neg =>
              by_cases h : i.val < 141070
              case pos =>
                have hir : i = (141069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141069
              case neg =>
                have hir : i = (141070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141070
        case neg =>
          by_cases h : i.val < 141074
          case pos =>
            by_cases h : i.val < 141072
            case pos =>
              have hir : i = (141071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141071
            case neg =>
              by_cases h : i.val < 141073
              case pos =>
                have hir : i = (141072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141072
              case neg =>
                have hir : i = (141073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141073
          case neg =>
            by_cases h : i.val < 141075
            case pos =>
              have hir : i = (141074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141074
            case neg =>
              by_cases h : i.val < 141076
              case pos =>
                have hir : i = (141075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141075
              case neg =>
                have hir : i = (141076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141076
      case neg =>
        by_cases h : i.val < 141083
        case pos =>
          by_cases h : i.val < 141080
          case pos =>
            by_cases h : i.val < 141078
            case pos =>
              have hir : i = (141077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141077
            case neg =>
              by_cases h : i.val < 141079
              case pos =>
                have hir : i = (141078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141078
              case neg =>
                have hir : i = (141079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141079
          case neg =>
            by_cases h : i.val < 141081
            case pos =>
              have hir : i = (141080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141080
            case neg =>
              by_cases h : i.val < 141082
              case pos =>
                have hir : i = (141081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141081
              case neg =>
                have hir : i = (141082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141082
        case neg =>
          by_cases h : i.val < 141086
          case pos =>
            by_cases h : i.val < 141084
            case pos =>
              have hir : i = (141083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141083
            case neg =>
              by_cases h : i.val < 141085
              case pos =>
                have hir : i = (141084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141084
              case neg =>
                have hir : i = (141085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141085
          case neg =>
            by_cases h : i.val < 141088
            case pos =>
              by_cases h : i.val < 141087
              case pos =>
                have hir : i = (141086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141086
              case neg =>
                have hir : i = (141087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141087
            case neg =>
              by_cases h : i.val < 141089
              case pos =>
                have hir : i = (141088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141088
              case neg =>
                have hir : i = (141089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141089
  case neg =>
    by_cases h : i.val < 141115
    case pos =>
      by_cases h : i.val < 141102
      case pos =>
        by_cases h : i.val < 141096
        case pos =>
          by_cases h : i.val < 141093
          case pos =>
            by_cases h : i.val < 141091
            case pos =>
              have hir : i = (141090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141090
            case neg =>
              by_cases h : i.val < 141092
              case pos =>
                have hir : i = (141091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141091
              case neg =>
                have hir : i = (141092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141092
          case neg =>
            by_cases h : i.val < 141094
            case pos =>
              have hir : i = (141093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141093
            case neg =>
              by_cases h : i.val < 141095
              case pos =>
                have hir : i = (141094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141094
              case neg =>
                have hir : i = (141095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141095
        case neg =>
          by_cases h : i.val < 141099
          case pos =>
            by_cases h : i.val < 141097
            case pos =>
              have hir : i = (141096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141096
            case neg =>
              by_cases h : i.val < 141098
              case pos =>
                have hir : i = (141097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141097
              case neg =>
                have hir : i = (141098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141098
          case neg =>
            by_cases h : i.val < 141100
            case pos =>
              have hir : i = (141099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141099
            case neg =>
              by_cases h : i.val < 141101
              case pos =>
                have hir : i = (141100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141100
              case neg =>
                have hir : i = (141101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141101
      case neg =>
        by_cases h : i.val < 141108
        case pos =>
          by_cases h : i.val < 141105
          case pos =>
            by_cases h : i.val < 141103
            case pos =>
              have hir : i = (141102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141102
            case neg =>
              by_cases h : i.val < 141104
              case pos =>
                have hir : i = (141103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141103
              case neg =>
                have hir : i = (141104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141104
          case neg =>
            by_cases h : i.val < 141106
            case pos =>
              have hir : i = (141105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141105
            case neg =>
              by_cases h : i.val < 141107
              case pos =>
                have hir : i = (141106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141106
              case neg =>
                have hir : i = (141107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141107
        case neg =>
          by_cases h : i.val < 141111
          case pos =>
            by_cases h : i.val < 141109
            case pos =>
              have hir : i = (141108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141108
            case neg =>
              by_cases h : i.val < 141110
              case pos =>
                have hir : i = (141109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141109
              case neg =>
                have hir : i = (141110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141110
          case neg =>
            by_cases h : i.val < 141113
            case pos =>
              by_cases h : i.val < 141112
              case pos =>
                have hir : i = (141111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141111
              case neg =>
                have hir : i = (141112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141112
            case neg =>
              by_cases h : i.val < 141114
              case pos =>
                have hir : i = (141113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141113
              case neg =>
                have hir : i = (141114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141114
    case neg =>
      by_cases h : i.val < 141127
      case pos =>
        by_cases h : i.val < 141121
        case pos =>
          by_cases h : i.val < 141118
          case pos =>
            by_cases h : i.val < 141116
            case pos =>
              have hir : i = (141115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141115
            case neg =>
              by_cases h : i.val < 141117
              case pos =>
                have hir : i = (141116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141116
              case neg =>
                have hir : i = (141117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141117
          case neg =>
            by_cases h : i.val < 141119
            case pos =>
              have hir : i = (141118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141118
            case neg =>
              by_cases h : i.val < 141120
              case pos =>
                have hir : i = (141119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141119
              case neg =>
                have hir : i = (141120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141120
        case neg =>
          by_cases h : i.val < 141124
          case pos =>
            by_cases h : i.val < 141122
            case pos =>
              have hir : i = (141121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141121
            case neg =>
              by_cases h : i.val < 141123
              case pos =>
                have hir : i = (141122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141122
              case neg =>
                have hir : i = (141123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141123
          case neg =>
            by_cases h : i.val < 141125
            case pos =>
              have hir : i = (141124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141124
            case neg =>
              by_cases h : i.val < 141126
              case pos =>
                have hir : i = (141125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141125
              case neg =>
                have hir : i = (141126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141126
      case neg =>
        by_cases h : i.val < 141133
        case pos =>
          by_cases h : i.val < 141130
          case pos =>
            by_cases h : i.val < 141128
            case pos =>
              have hir : i = (141127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141127
            case neg =>
              by_cases h : i.val < 141129
              case pos =>
                have hir : i = (141128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141128
              case neg =>
                have hir : i = (141129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141129
          case neg =>
            by_cases h : i.val < 141131
            case pos =>
              have hir : i = (141130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141130
            case neg =>
              by_cases h : i.val < 141132
              case pos =>
                have hir : i = (141131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141131
              case neg =>
                have hir : i = (141132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141132
        case neg =>
          by_cases h : i.val < 141136
          case pos =>
            by_cases h : i.val < 141134
            case pos =>
              have hir : i = (141133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141133
            case neg =>
              by_cases h : i.val < 141135
              case pos =>
                have hir : i = (141134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141134
              case neg =>
                have hir : i = (141135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141135
          case neg =>
            by_cases h : i.val < 141138
            case pos =>
              by_cases h : i.val < 141137
              case pos =>
                have hir : i = (141136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141136
              case neg =>
                have hir : i = (141137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141137
            case neg =>
              by_cases h : i.val < 141139
              case pos =>
                have hir : i = (141138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141138
              case neg =>
                have hir : i = (141139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I074

/-- The complete scalar relation interval [141140,141240). -/
theorem I075 (i : Fin 149155) (hlo : 141140 ≤ i.val) (hhi : i.val < 141240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 141190
  case pos =>
    by_cases h : i.val < 141165
    case pos =>
      by_cases h : i.val < 141152
      case pos =>
        by_cases h : i.val < 141146
        case pos =>
          by_cases h : i.val < 141143
          case pos =>
            by_cases h : i.val < 141141
            case pos =>
              have hir : i = (141140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141140
            case neg =>
              by_cases h : i.val < 141142
              case pos =>
                have hir : i = (141141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141141
              case neg =>
                have hir : i = (141142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141142
          case neg =>
            by_cases h : i.val < 141144
            case pos =>
              have hir : i = (141143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141143
            case neg =>
              by_cases h : i.val < 141145
              case pos =>
                have hir : i = (141144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141144
              case neg =>
                have hir : i = (141145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141145
        case neg =>
          by_cases h : i.val < 141149
          case pos =>
            by_cases h : i.val < 141147
            case pos =>
              have hir : i = (141146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141146
            case neg =>
              by_cases h : i.val < 141148
              case pos =>
                have hir : i = (141147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141147
              case neg =>
                have hir : i = (141148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141148
          case neg =>
            by_cases h : i.val < 141150
            case pos =>
              have hir : i = (141149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141149
            case neg =>
              by_cases h : i.val < 141151
              case pos =>
                have hir : i = (141150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141150
              case neg =>
                have hir : i = (141151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141151
      case neg =>
        by_cases h : i.val < 141158
        case pos =>
          by_cases h : i.val < 141155
          case pos =>
            by_cases h : i.val < 141153
            case pos =>
              have hir : i = (141152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141152
            case neg =>
              by_cases h : i.val < 141154
              case pos =>
                have hir : i = (141153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141153
              case neg =>
                have hir : i = (141154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141154
          case neg =>
            by_cases h : i.val < 141156
            case pos =>
              have hir : i = (141155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141155
            case neg =>
              by_cases h : i.val < 141157
              case pos =>
                have hir : i = (141156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141156
              case neg =>
                have hir : i = (141157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141157
        case neg =>
          by_cases h : i.val < 141161
          case pos =>
            by_cases h : i.val < 141159
            case pos =>
              have hir : i = (141158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141158
            case neg =>
              by_cases h : i.val < 141160
              case pos =>
                have hir : i = (141159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141159
              case neg =>
                have hir : i = (141160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141160
          case neg =>
            by_cases h : i.val < 141163
            case pos =>
              by_cases h : i.val < 141162
              case pos =>
                have hir : i = (141161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141161
              case neg =>
                have hir : i = (141162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141162
            case neg =>
              by_cases h : i.val < 141164
              case pos =>
                have hir : i = (141163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141163
              case neg =>
                have hir : i = (141164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141164
    case neg =>
      by_cases h : i.val < 141177
      case pos =>
        by_cases h : i.val < 141171
        case pos =>
          by_cases h : i.val < 141168
          case pos =>
            by_cases h : i.val < 141166
            case pos =>
              have hir : i = (141165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141165
            case neg =>
              by_cases h : i.val < 141167
              case pos =>
                have hir : i = (141166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141166
              case neg =>
                have hir : i = (141167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141167
          case neg =>
            by_cases h : i.val < 141169
            case pos =>
              have hir : i = (141168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141168
            case neg =>
              by_cases h : i.val < 141170
              case pos =>
                have hir : i = (141169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141169
              case neg =>
                have hir : i = (141170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141170
        case neg =>
          by_cases h : i.val < 141174
          case pos =>
            by_cases h : i.val < 141172
            case pos =>
              have hir : i = (141171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141171
            case neg =>
              by_cases h : i.val < 141173
              case pos =>
                have hir : i = (141172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141172
              case neg =>
                have hir : i = (141173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141173
          case neg =>
            by_cases h : i.val < 141175
            case pos =>
              have hir : i = (141174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141174
            case neg =>
              by_cases h : i.val < 141176
              case pos =>
                have hir : i = (141175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141175
              case neg =>
                have hir : i = (141176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141176
      case neg =>
        by_cases h : i.val < 141183
        case pos =>
          by_cases h : i.val < 141180
          case pos =>
            by_cases h : i.val < 141178
            case pos =>
              have hir : i = (141177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141177
            case neg =>
              by_cases h : i.val < 141179
              case pos =>
                have hir : i = (141178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141178
              case neg =>
                have hir : i = (141179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141179
          case neg =>
            by_cases h : i.val < 141181
            case pos =>
              have hir : i = (141180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141180
            case neg =>
              by_cases h : i.val < 141182
              case pos =>
                have hir : i = (141181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141181
              case neg =>
                have hir : i = (141182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141182
        case neg =>
          by_cases h : i.val < 141186
          case pos =>
            by_cases h : i.val < 141184
            case pos =>
              have hir : i = (141183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141183
            case neg =>
              by_cases h : i.val < 141185
              case pos =>
                have hir : i = (141184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141184
              case neg =>
                have hir : i = (141185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141185
          case neg =>
            by_cases h : i.val < 141188
            case pos =>
              by_cases h : i.val < 141187
              case pos =>
                have hir : i = (141186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141186
              case neg =>
                have hir : i = (141187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141187
            case neg =>
              by_cases h : i.val < 141189
              case pos =>
                have hir : i = (141188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141188
              case neg =>
                have hir : i = (141189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141189
  case neg =>
    by_cases h : i.val < 141215
    case pos =>
      by_cases h : i.val < 141202
      case pos =>
        by_cases h : i.val < 141196
        case pos =>
          by_cases h : i.val < 141193
          case pos =>
            by_cases h : i.val < 141191
            case pos =>
              have hir : i = (141190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141190
            case neg =>
              by_cases h : i.val < 141192
              case pos =>
                have hir : i = (141191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141191
              case neg =>
                have hir : i = (141192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141192
          case neg =>
            by_cases h : i.val < 141194
            case pos =>
              have hir : i = (141193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141193
            case neg =>
              by_cases h : i.val < 141195
              case pos =>
                have hir : i = (141194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141194
              case neg =>
                have hir : i = (141195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141195
        case neg =>
          by_cases h : i.val < 141199
          case pos =>
            by_cases h : i.val < 141197
            case pos =>
              have hir : i = (141196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141196
            case neg =>
              by_cases h : i.val < 141198
              case pos =>
                have hir : i = (141197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141197
              case neg =>
                have hir : i = (141198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141198
          case neg =>
            by_cases h : i.val < 141200
            case pos =>
              have hir : i = (141199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141199
            case neg =>
              by_cases h : i.val < 141201
              case pos =>
                have hir : i = (141200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141200
              case neg =>
                have hir : i = (141201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141201
      case neg =>
        by_cases h : i.val < 141208
        case pos =>
          by_cases h : i.val < 141205
          case pos =>
            by_cases h : i.val < 141203
            case pos =>
              have hir : i = (141202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141202
            case neg =>
              by_cases h : i.val < 141204
              case pos =>
                have hir : i = (141203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141203
              case neg =>
                have hir : i = (141204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141204
          case neg =>
            by_cases h : i.val < 141206
            case pos =>
              have hir : i = (141205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141205
            case neg =>
              by_cases h : i.val < 141207
              case pos =>
                have hir : i = (141206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141206
              case neg =>
                have hir : i = (141207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141207
        case neg =>
          by_cases h : i.val < 141211
          case pos =>
            by_cases h : i.val < 141209
            case pos =>
              have hir : i = (141208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141208
            case neg =>
              by_cases h : i.val < 141210
              case pos =>
                have hir : i = (141209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141209
              case neg =>
                have hir : i = (141210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141210
          case neg =>
            by_cases h : i.val < 141213
            case pos =>
              by_cases h : i.val < 141212
              case pos =>
                have hir : i = (141211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141211
              case neg =>
                have hir : i = (141212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141212
            case neg =>
              by_cases h : i.val < 141214
              case pos =>
                have hir : i = (141213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141213
              case neg =>
                have hir : i = (141214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141214
    case neg =>
      by_cases h : i.val < 141227
      case pos =>
        by_cases h : i.val < 141221
        case pos =>
          by_cases h : i.val < 141218
          case pos =>
            by_cases h : i.val < 141216
            case pos =>
              have hir : i = (141215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141215
            case neg =>
              by_cases h : i.val < 141217
              case pos =>
                have hir : i = (141216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141216
              case neg =>
                have hir : i = (141217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141217
          case neg =>
            by_cases h : i.val < 141219
            case pos =>
              have hir : i = (141218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141218
            case neg =>
              by_cases h : i.val < 141220
              case pos =>
                have hir : i = (141219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141219
              case neg =>
                have hir : i = (141220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141220
        case neg =>
          by_cases h : i.val < 141224
          case pos =>
            by_cases h : i.val < 141222
            case pos =>
              have hir : i = (141221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141221
            case neg =>
              by_cases h : i.val < 141223
              case pos =>
                have hir : i = (141222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141222
              case neg =>
                have hir : i = (141223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141223
          case neg =>
            by_cases h : i.val < 141225
            case pos =>
              have hir : i = (141224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141224
            case neg =>
              by_cases h : i.val < 141226
              case pos =>
                have hir : i = (141225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141225
              case neg =>
                have hir : i = (141226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141226
      case neg =>
        by_cases h : i.val < 141233
        case pos =>
          by_cases h : i.val < 141230
          case pos =>
            by_cases h : i.val < 141228
            case pos =>
              have hir : i = (141227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141227
            case neg =>
              by_cases h : i.val < 141229
              case pos =>
                have hir : i = (141228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141228
              case neg =>
                have hir : i = (141229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141229
          case neg =>
            by_cases h : i.val < 141231
            case pos =>
              have hir : i = (141230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141230
            case neg =>
              by_cases h : i.val < 141232
              case pos =>
                have hir : i = (141231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141231
              case neg =>
                have hir : i = (141232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141232
        case neg =>
          by_cases h : i.val < 141236
          case pos =>
            by_cases h : i.val < 141234
            case pos =>
              have hir : i = (141233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141233
            case neg =>
              by_cases h : i.val < 141235
              case pos =>
                have hir : i = (141234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141234
              case neg =>
                have hir : i = (141235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141235
          case neg =>
            by_cases h : i.val < 141238
            case pos =>
              by_cases h : i.val < 141237
              case pos =>
                have hir : i = (141236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141236
              case neg =>
                have hir : i = (141237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141237
            case neg =>
              by_cases h : i.val < 141239
              case pos =>
                have hir : i = (141238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141238
              case neg =>
                have hir : i = (141239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I075

/-- The complete scalar relation interval [141240,141340). -/
theorem I076 (i : Fin 149155) (hlo : 141240 ≤ i.val) (hhi : i.val < 141340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 141290
  case pos =>
    by_cases h : i.val < 141265
    case pos =>
      by_cases h : i.val < 141252
      case pos =>
        by_cases h : i.val < 141246
        case pos =>
          by_cases h : i.val < 141243
          case pos =>
            by_cases h : i.val < 141241
            case pos =>
              have hir : i = (141240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141240
            case neg =>
              by_cases h : i.val < 141242
              case pos =>
                have hir : i = (141241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141241
              case neg =>
                have hir : i = (141242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141242
          case neg =>
            by_cases h : i.val < 141244
            case pos =>
              have hir : i = (141243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141243
            case neg =>
              by_cases h : i.val < 141245
              case pos =>
                have hir : i = (141244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141244
              case neg =>
                have hir : i = (141245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141245
        case neg =>
          by_cases h : i.val < 141249
          case pos =>
            by_cases h : i.val < 141247
            case pos =>
              have hir : i = (141246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141246
            case neg =>
              by_cases h : i.val < 141248
              case pos =>
                have hir : i = (141247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141247
              case neg =>
                have hir : i = (141248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141248
          case neg =>
            by_cases h : i.val < 141250
            case pos =>
              have hir : i = (141249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141249
            case neg =>
              by_cases h : i.val < 141251
              case pos =>
                have hir : i = (141250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141250
              case neg =>
                have hir : i = (141251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141251
      case neg =>
        by_cases h : i.val < 141258
        case pos =>
          by_cases h : i.val < 141255
          case pos =>
            by_cases h : i.val < 141253
            case pos =>
              have hir : i = (141252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141252
            case neg =>
              by_cases h : i.val < 141254
              case pos =>
                have hir : i = (141253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141253
              case neg =>
                have hir : i = (141254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141254
          case neg =>
            by_cases h : i.val < 141256
            case pos =>
              have hir : i = (141255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141255
            case neg =>
              by_cases h : i.val < 141257
              case pos =>
                have hir : i = (141256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141256
              case neg =>
                have hir : i = (141257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141257
        case neg =>
          by_cases h : i.val < 141261
          case pos =>
            by_cases h : i.val < 141259
            case pos =>
              have hir : i = (141258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141258
            case neg =>
              by_cases h : i.val < 141260
              case pos =>
                have hir : i = (141259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141259
              case neg =>
                have hir : i = (141260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141260
          case neg =>
            by_cases h : i.val < 141263
            case pos =>
              by_cases h : i.val < 141262
              case pos =>
                have hir : i = (141261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141261
              case neg =>
                have hir : i = (141262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141262
            case neg =>
              by_cases h : i.val < 141264
              case pos =>
                have hir : i = (141263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141263
              case neg =>
                have hir : i = (141264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141264
    case neg =>
      by_cases h : i.val < 141277
      case pos =>
        by_cases h : i.val < 141271
        case pos =>
          by_cases h : i.val < 141268
          case pos =>
            by_cases h : i.val < 141266
            case pos =>
              have hir : i = (141265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141265
            case neg =>
              by_cases h : i.val < 141267
              case pos =>
                have hir : i = (141266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141266
              case neg =>
                have hir : i = (141267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141267
          case neg =>
            by_cases h : i.val < 141269
            case pos =>
              have hir : i = (141268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141268
            case neg =>
              by_cases h : i.val < 141270
              case pos =>
                have hir : i = (141269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141269
              case neg =>
                have hir : i = (141270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141270
        case neg =>
          by_cases h : i.val < 141274
          case pos =>
            by_cases h : i.val < 141272
            case pos =>
              have hir : i = (141271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141271
            case neg =>
              by_cases h : i.val < 141273
              case pos =>
                have hir : i = (141272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141272
              case neg =>
                have hir : i = (141273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141273
          case neg =>
            by_cases h : i.val < 141275
            case pos =>
              have hir : i = (141274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141274
            case neg =>
              by_cases h : i.val < 141276
              case pos =>
                have hir : i = (141275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141275
              case neg =>
                have hir : i = (141276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141276
      case neg =>
        by_cases h : i.val < 141283
        case pos =>
          by_cases h : i.val < 141280
          case pos =>
            by_cases h : i.val < 141278
            case pos =>
              have hir : i = (141277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141277
            case neg =>
              by_cases h : i.val < 141279
              case pos =>
                have hir : i = (141278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141278
              case neg =>
                have hir : i = (141279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141279
          case neg =>
            by_cases h : i.val < 141281
            case pos =>
              have hir : i = (141280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141280
            case neg =>
              by_cases h : i.val < 141282
              case pos =>
                have hir : i = (141281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141281
              case neg =>
                have hir : i = (141282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141282
        case neg =>
          by_cases h : i.val < 141286
          case pos =>
            by_cases h : i.val < 141284
            case pos =>
              have hir : i = (141283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141283
            case neg =>
              by_cases h : i.val < 141285
              case pos =>
                have hir : i = (141284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141284
              case neg =>
                have hir : i = (141285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141285
          case neg =>
            by_cases h : i.val < 141288
            case pos =>
              by_cases h : i.val < 141287
              case pos =>
                have hir : i = (141286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141286
              case neg =>
                have hir : i = (141287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141287
            case neg =>
              by_cases h : i.val < 141289
              case pos =>
                have hir : i = (141288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141288
              case neg =>
                have hir : i = (141289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141289
  case neg =>
    by_cases h : i.val < 141315
    case pos =>
      by_cases h : i.val < 141302
      case pos =>
        by_cases h : i.val < 141296
        case pos =>
          by_cases h : i.val < 141293
          case pos =>
            by_cases h : i.val < 141291
            case pos =>
              have hir : i = (141290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141290
            case neg =>
              by_cases h : i.val < 141292
              case pos =>
                have hir : i = (141291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141291
              case neg =>
                have hir : i = (141292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141292
          case neg =>
            by_cases h : i.val < 141294
            case pos =>
              have hir : i = (141293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141293
            case neg =>
              by_cases h : i.val < 141295
              case pos =>
                have hir : i = (141294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141294
              case neg =>
                have hir : i = (141295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141295
        case neg =>
          by_cases h : i.val < 141299
          case pos =>
            by_cases h : i.val < 141297
            case pos =>
              have hir : i = (141296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141296
            case neg =>
              by_cases h : i.val < 141298
              case pos =>
                have hir : i = (141297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141297
              case neg =>
                have hir : i = (141298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141298
          case neg =>
            by_cases h : i.val < 141300
            case pos =>
              have hir : i = (141299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141299
            case neg =>
              by_cases h : i.val < 141301
              case pos =>
                have hir : i = (141300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141300
              case neg =>
                have hir : i = (141301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141301
      case neg =>
        by_cases h : i.val < 141308
        case pos =>
          by_cases h : i.val < 141305
          case pos =>
            by_cases h : i.val < 141303
            case pos =>
              have hir : i = (141302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141302
            case neg =>
              by_cases h : i.val < 141304
              case pos =>
                have hir : i = (141303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141303
              case neg =>
                have hir : i = (141304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141304
          case neg =>
            by_cases h : i.val < 141306
            case pos =>
              have hir : i = (141305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141305
            case neg =>
              by_cases h : i.val < 141307
              case pos =>
                have hir : i = (141306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141306
              case neg =>
                have hir : i = (141307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141307
        case neg =>
          by_cases h : i.val < 141311
          case pos =>
            by_cases h : i.val < 141309
            case pos =>
              have hir : i = (141308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141308
            case neg =>
              by_cases h : i.val < 141310
              case pos =>
                have hir : i = (141309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141309
              case neg =>
                have hir : i = (141310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141310
          case neg =>
            by_cases h : i.val < 141313
            case pos =>
              by_cases h : i.val < 141312
              case pos =>
                have hir : i = (141311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141311
              case neg =>
                have hir : i = (141312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141312
            case neg =>
              by_cases h : i.val < 141314
              case pos =>
                have hir : i = (141313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141313
              case neg =>
                have hir : i = (141314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141314
    case neg =>
      by_cases h : i.val < 141327
      case pos =>
        by_cases h : i.val < 141321
        case pos =>
          by_cases h : i.val < 141318
          case pos =>
            by_cases h : i.val < 141316
            case pos =>
              have hir : i = (141315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141315
            case neg =>
              by_cases h : i.val < 141317
              case pos =>
                have hir : i = (141316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141316
              case neg =>
                have hir : i = (141317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141317
          case neg =>
            by_cases h : i.val < 141319
            case pos =>
              have hir : i = (141318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141318
            case neg =>
              by_cases h : i.val < 141320
              case pos =>
                have hir : i = (141319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141319
              case neg =>
                have hir : i = (141320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141320
        case neg =>
          by_cases h : i.val < 141324
          case pos =>
            by_cases h : i.val < 141322
            case pos =>
              have hir : i = (141321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141321
            case neg =>
              by_cases h : i.val < 141323
              case pos =>
                have hir : i = (141322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141322
              case neg =>
                have hir : i = (141323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141323
          case neg =>
            by_cases h : i.val < 141325
            case pos =>
              have hir : i = (141324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141324
            case neg =>
              by_cases h : i.val < 141326
              case pos =>
                have hir : i = (141325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141325
              case neg =>
                have hir : i = (141326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141326
      case neg =>
        by_cases h : i.val < 141333
        case pos =>
          by_cases h : i.val < 141330
          case pos =>
            by_cases h : i.val < 141328
            case pos =>
              have hir : i = (141327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141327
            case neg =>
              by_cases h : i.val < 141329
              case pos =>
                have hir : i = (141328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141328
              case neg =>
                have hir : i = (141329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141329
          case neg =>
            by_cases h : i.val < 141331
            case pos =>
              have hir : i = (141330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141330
            case neg =>
              by_cases h : i.val < 141332
              case pos =>
                have hir : i = (141331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141331
              case neg =>
                have hir : i = (141332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141332
        case neg =>
          by_cases h : i.val < 141336
          case pos =>
            by_cases h : i.val < 141334
            case pos =>
              have hir : i = (141333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141333
            case neg =>
              by_cases h : i.val < 141335
              case pos =>
                have hir : i = (141334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141334
              case neg =>
                have hir : i = (141335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141335
          case neg =>
            by_cases h : i.val < 141338
            case pos =>
              by_cases h : i.val < 141337
              case pos =>
                have hir : i = (141336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141336
              case neg =>
                have hir : i = (141337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141337
            case neg =>
              by_cases h : i.val < 141339
              case pos =>
                have hir : i = (141338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141338
              case neg =>
                have hir : i = (141339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I076

/-- The complete scalar relation interval [141340,141440). -/
theorem I077 (i : Fin 149155) (hlo : 141340 ≤ i.val) (hhi : i.val < 141440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 141390
  case pos =>
    by_cases h : i.val < 141365
    case pos =>
      by_cases h : i.val < 141352
      case pos =>
        by_cases h : i.val < 141346
        case pos =>
          by_cases h : i.val < 141343
          case pos =>
            by_cases h : i.val < 141341
            case pos =>
              have hir : i = (141340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141340
            case neg =>
              by_cases h : i.val < 141342
              case pos =>
                have hir : i = (141341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141341
              case neg =>
                have hir : i = (141342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141342
          case neg =>
            by_cases h : i.val < 141344
            case pos =>
              have hir : i = (141343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141343
            case neg =>
              by_cases h : i.val < 141345
              case pos =>
                have hir : i = (141344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141344
              case neg =>
                have hir : i = (141345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141345
        case neg =>
          by_cases h : i.val < 141349
          case pos =>
            by_cases h : i.val < 141347
            case pos =>
              have hir : i = (141346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141346
            case neg =>
              by_cases h : i.val < 141348
              case pos =>
                have hir : i = (141347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141347
              case neg =>
                have hir : i = (141348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141348
          case neg =>
            by_cases h : i.val < 141350
            case pos =>
              have hir : i = (141349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141349
            case neg =>
              by_cases h : i.val < 141351
              case pos =>
                have hir : i = (141350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141350
              case neg =>
                have hir : i = (141351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141351
      case neg =>
        by_cases h : i.val < 141358
        case pos =>
          by_cases h : i.val < 141355
          case pos =>
            by_cases h : i.val < 141353
            case pos =>
              have hir : i = (141352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141352
            case neg =>
              by_cases h : i.val < 141354
              case pos =>
                have hir : i = (141353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141353
              case neg =>
                have hir : i = (141354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141354
          case neg =>
            by_cases h : i.val < 141356
            case pos =>
              have hir : i = (141355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141355
            case neg =>
              by_cases h : i.val < 141357
              case pos =>
                have hir : i = (141356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141356
              case neg =>
                have hir : i = (141357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141357
        case neg =>
          by_cases h : i.val < 141361
          case pos =>
            by_cases h : i.val < 141359
            case pos =>
              have hir : i = (141358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141358
            case neg =>
              by_cases h : i.val < 141360
              case pos =>
                have hir : i = (141359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141359
              case neg =>
                have hir : i = (141360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141360
          case neg =>
            by_cases h : i.val < 141363
            case pos =>
              by_cases h : i.val < 141362
              case pos =>
                have hir : i = (141361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141361
              case neg =>
                have hir : i = (141362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141362
            case neg =>
              by_cases h : i.val < 141364
              case pos =>
                have hir : i = (141363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141363
              case neg =>
                have hir : i = (141364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141364
    case neg =>
      by_cases h : i.val < 141377
      case pos =>
        by_cases h : i.val < 141371
        case pos =>
          by_cases h : i.val < 141368
          case pos =>
            by_cases h : i.val < 141366
            case pos =>
              have hir : i = (141365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141365
            case neg =>
              by_cases h : i.val < 141367
              case pos =>
                have hir : i = (141366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141366
              case neg =>
                have hir : i = (141367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141367
          case neg =>
            by_cases h : i.val < 141369
            case pos =>
              have hir : i = (141368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141368
            case neg =>
              by_cases h : i.val < 141370
              case pos =>
                have hir : i = (141369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141369
              case neg =>
                have hir : i = (141370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141370
        case neg =>
          by_cases h : i.val < 141374
          case pos =>
            by_cases h : i.val < 141372
            case pos =>
              have hir : i = (141371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141371
            case neg =>
              by_cases h : i.val < 141373
              case pos =>
                have hir : i = (141372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141372
              case neg =>
                have hir : i = (141373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141373
          case neg =>
            by_cases h : i.val < 141375
            case pos =>
              have hir : i = (141374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141374
            case neg =>
              by_cases h : i.val < 141376
              case pos =>
                have hir : i = (141375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141375
              case neg =>
                have hir : i = (141376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141376
      case neg =>
        by_cases h : i.val < 141383
        case pos =>
          by_cases h : i.val < 141380
          case pos =>
            by_cases h : i.val < 141378
            case pos =>
              have hir : i = (141377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141377
            case neg =>
              by_cases h : i.val < 141379
              case pos =>
                have hir : i = (141378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141378
              case neg =>
                have hir : i = (141379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141379
          case neg =>
            by_cases h : i.val < 141381
            case pos =>
              have hir : i = (141380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141380
            case neg =>
              by_cases h : i.val < 141382
              case pos =>
                have hir : i = (141381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141381
              case neg =>
                have hir : i = (141382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141382
        case neg =>
          by_cases h : i.val < 141386
          case pos =>
            by_cases h : i.val < 141384
            case pos =>
              have hir : i = (141383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141383
            case neg =>
              by_cases h : i.val < 141385
              case pos =>
                have hir : i = (141384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141384
              case neg =>
                have hir : i = (141385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141385
          case neg =>
            by_cases h : i.val < 141388
            case pos =>
              by_cases h : i.val < 141387
              case pos =>
                have hir : i = (141386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141386
              case neg =>
                have hir : i = (141387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141387
            case neg =>
              by_cases h : i.val < 141389
              case pos =>
                have hir : i = (141388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141388
              case neg =>
                have hir : i = (141389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141389
  case neg =>
    by_cases h : i.val < 141415
    case pos =>
      by_cases h : i.val < 141402
      case pos =>
        by_cases h : i.val < 141396
        case pos =>
          by_cases h : i.val < 141393
          case pos =>
            by_cases h : i.val < 141391
            case pos =>
              have hir : i = (141390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141390
            case neg =>
              by_cases h : i.val < 141392
              case pos =>
                have hir : i = (141391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141391
              case neg =>
                have hir : i = (141392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141392
          case neg =>
            by_cases h : i.val < 141394
            case pos =>
              have hir : i = (141393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141393
            case neg =>
              by_cases h : i.val < 141395
              case pos =>
                have hir : i = (141394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141394
              case neg =>
                have hir : i = (141395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141395
        case neg =>
          by_cases h : i.val < 141399
          case pos =>
            by_cases h : i.val < 141397
            case pos =>
              have hir : i = (141396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141396
            case neg =>
              by_cases h : i.val < 141398
              case pos =>
                have hir : i = (141397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141397
              case neg =>
                have hir : i = (141398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141398
          case neg =>
            by_cases h : i.val < 141400
            case pos =>
              have hir : i = (141399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141399
            case neg =>
              by_cases h : i.val < 141401
              case pos =>
                have hir : i = (141400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141400
              case neg =>
                have hir : i = (141401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141401
      case neg =>
        by_cases h : i.val < 141408
        case pos =>
          by_cases h : i.val < 141405
          case pos =>
            by_cases h : i.val < 141403
            case pos =>
              have hir : i = (141402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141402
            case neg =>
              by_cases h : i.val < 141404
              case pos =>
                have hir : i = (141403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141403
              case neg =>
                have hir : i = (141404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141404
          case neg =>
            by_cases h : i.val < 141406
            case pos =>
              have hir : i = (141405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141405
            case neg =>
              by_cases h : i.val < 141407
              case pos =>
                have hir : i = (141406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141406
              case neg =>
                have hir : i = (141407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141407
        case neg =>
          by_cases h : i.val < 141411
          case pos =>
            by_cases h : i.val < 141409
            case pos =>
              have hir : i = (141408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141408
            case neg =>
              by_cases h : i.val < 141410
              case pos =>
                have hir : i = (141409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141409
              case neg =>
                have hir : i = (141410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141410
          case neg =>
            by_cases h : i.val < 141413
            case pos =>
              by_cases h : i.val < 141412
              case pos =>
                have hir : i = (141411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141411
              case neg =>
                have hir : i = (141412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141412
            case neg =>
              by_cases h : i.val < 141414
              case pos =>
                have hir : i = (141413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141413
              case neg =>
                have hir : i = (141414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141414
    case neg =>
      by_cases h : i.val < 141427
      case pos =>
        by_cases h : i.val < 141421
        case pos =>
          by_cases h : i.val < 141418
          case pos =>
            by_cases h : i.val < 141416
            case pos =>
              have hir : i = (141415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141415
            case neg =>
              by_cases h : i.val < 141417
              case pos =>
                have hir : i = (141416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141416
              case neg =>
                have hir : i = (141417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141417
          case neg =>
            by_cases h : i.val < 141419
            case pos =>
              have hir : i = (141418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141418
            case neg =>
              by_cases h : i.val < 141420
              case pos =>
                have hir : i = (141419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141419
              case neg =>
                have hir : i = (141420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141420
        case neg =>
          by_cases h : i.val < 141424
          case pos =>
            by_cases h : i.val < 141422
            case pos =>
              have hir : i = (141421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141421
            case neg =>
              by_cases h : i.val < 141423
              case pos =>
                have hir : i = (141422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141422
              case neg =>
                have hir : i = (141423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141423
          case neg =>
            by_cases h : i.val < 141425
            case pos =>
              have hir : i = (141424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141424
            case neg =>
              by_cases h : i.val < 141426
              case pos =>
                have hir : i = (141425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141425
              case neg =>
                have hir : i = (141426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141426
      case neg =>
        by_cases h : i.val < 141433
        case pos =>
          by_cases h : i.val < 141430
          case pos =>
            by_cases h : i.val < 141428
            case pos =>
              have hir : i = (141427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141427
            case neg =>
              by_cases h : i.val < 141429
              case pos =>
                have hir : i = (141428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141428
              case neg =>
                have hir : i = (141429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141429
          case neg =>
            by_cases h : i.val < 141431
            case pos =>
              have hir : i = (141430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141430
            case neg =>
              by_cases h : i.val < 141432
              case pos =>
                have hir : i = (141431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141431
              case neg =>
                have hir : i = (141432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141432
        case neg =>
          by_cases h : i.val < 141436
          case pos =>
            by_cases h : i.val < 141434
            case pos =>
              have hir : i = (141433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141433
            case neg =>
              by_cases h : i.val < 141435
              case pos =>
                have hir : i = (141434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141434
              case neg =>
                have hir : i = (141435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141435
          case neg =>
            by_cases h : i.val < 141438
            case pos =>
              by_cases h : i.val < 141437
              case pos =>
                have hir : i = (141436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141436
              case neg =>
                have hir : i = (141437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141437
            case neg =>
              by_cases h : i.val < 141439
              case pos =>
                have hir : i = (141438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141438
              case neg =>
                have hir : i = (141439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I077

/-- The complete scalar relation interval [141440,141540). -/
theorem I078 (i : Fin 149155) (hlo : 141440 ≤ i.val) (hhi : i.val < 141540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 141490
  case pos =>
    by_cases h : i.val < 141465
    case pos =>
      by_cases h : i.val < 141452
      case pos =>
        by_cases h : i.val < 141446
        case pos =>
          by_cases h : i.val < 141443
          case pos =>
            by_cases h : i.val < 141441
            case pos =>
              have hir : i = (141440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141440
            case neg =>
              by_cases h : i.val < 141442
              case pos =>
                have hir : i = (141441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141441
              case neg =>
                have hir : i = (141442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141442
          case neg =>
            by_cases h : i.val < 141444
            case pos =>
              have hir : i = (141443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141443
            case neg =>
              by_cases h : i.val < 141445
              case pos =>
                have hir : i = (141444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141444
              case neg =>
                have hir : i = (141445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141445
        case neg =>
          by_cases h : i.val < 141449
          case pos =>
            by_cases h : i.val < 141447
            case pos =>
              have hir : i = (141446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141446
            case neg =>
              by_cases h : i.val < 141448
              case pos =>
                have hir : i = (141447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141447
              case neg =>
                have hir : i = (141448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141448
          case neg =>
            by_cases h : i.val < 141450
            case pos =>
              have hir : i = (141449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141449
            case neg =>
              by_cases h : i.val < 141451
              case pos =>
                have hir : i = (141450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141450
              case neg =>
                have hir : i = (141451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141451
      case neg =>
        by_cases h : i.val < 141458
        case pos =>
          by_cases h : i.val < 141455
          case pos =>
            by_cases h : i.val < 141453
            case pos =>
              have hir : i = (141452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141452
            case neg =>
              by_cases h : i.val < 141454
              case pos =>
                have hir : i = (141453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141453
              case neg =>
                have hir : i = (141454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141454
          case neg =>
            by_cases h : i.val < 141456
            case pos =>
              have hir : i = (141455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141455
            case neg =>
              by_cases h : i.val < 141457
              case pos =>
                have hir : i = (141456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141456
              case neg =>
                have hir : i = (141457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141457
        case neg =>
          by_cases h : i.val < 141461
          case pos =>
            by_cases h : i.val < 141459
            case pos =>
              have hir : i = (141458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141458
            case neg =>
              by_cases h : i.val < 141460
              case pos =>
                have hir : i = (141459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141459
              case neg =>
                have hir : i = (141460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141460
          case neg =>
            by_cases h : i.val < 141463
            case pos =>
              by_cases h : i.val < 141462
              case pos =>
                have hir : i = (141461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141461
              case neg =>
                have hir : i = (141462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141462
            case neg =>
              by_cases h : i.val < 141464
              case pos =>
                have hir : i = (141463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141463
              case neg =>
                have hir : i = (141464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141464
    case neg =>
      by_cases h : i.val < 141477
      case pos =>
        by_cases h : i.val < 141471
        case pos =>
          by_cases h : i.val < 141468
          case pos =>
            by_cases h : i.val < 141466
            case pos =>
              have hir : i = (141465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141465
            case neg =>
              by_cases h : i.val < 141467
              case pos =>
                have hir : i = (141466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141466
              case neg =>
                have hir : i = (141467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141467
          case neg =>
            by_cases h : i.val < 141469
            case pos =>
              have hir : i = (141468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141468
            case neg =>
              by_cases h : i.val < 141470
              case pos =>
                have hir : i = (141469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141469
              case neg =>
                have hir : i = (141470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141470
        case neg =>
          by_cases h : i.val < 141474
          case pos =>
            by_cases h : i.val < 141472
            case pos =>
              have hir : i = (141471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141471
            case neg =>
              by_cases h : i.val < 141473
              case pos =>
                have hir : i = (141472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141472
              case neg =>
                have hir : i = (141473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141473
          case neg =>
            by_cases h : i.val < 141475
            case pos =>
              have hir : i = (141474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141474
            case neg =>
              by_cases h : i.val < 141476
              case pos =>
                have hir : i = (141475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141475
              case neg =>
                have hir : i = (141476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141476
      case neg =>
        by_cases h : i.val < 141483
        case pos =>
          by_cases h : i.val < 141480
          case pos =>
            by_cases h : i.val < 141478
            case pos =>
              have hir : i = (141477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141477
            case neg =>
              by_cases h : i.val < 141479
              case pos =>
                have hir : i = (141478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141478
              case neg =>
                have hir : i = (141479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141479
          case neg =>
            by_cases h : i.val < 141481
            case pos =>
              have hir : i = (141480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141480
            case neg =>
              by_cases h : i.val < 141482
              case pos =>
                have hir : i = (141481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141481
              case neg =>
                have hir : i = (141482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141482
        case neg =>
          by_cases h : i.val < 141486
          case pos =>
            by_cases h : i.val < 141484
            case pos =>
              have hir : i = (141483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141483
            case neg =>
              by_cases h : i.val < 141485
              case pos =>
                have hir : i = (141484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141484
              case neg =>
                have hir : i = (141485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141485
          case neg =>
            by_cases h : i.val < 141488
            case pos =>
              by_cases h : i.val < 141487
              case pos =>
                have hir : i = (141486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141486
              case neg =>
                have hir : i = (141487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141487
            case neg =>
              by_cases h : i.val < 141489
              case pos =>
                have hir : i = (141488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141488
              case neg =>
                have hir : i = (141489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141489
  case neg =>
    by_cases h : i.val < 141515
    case pos =>
      by_cases h : i.val < 141502
      case pos =>
        by_cases h : i.val < 141496
        case pos =>
          by_cases h : i.val < 141493
          case pos =>
            by_cases h : i.val < 141491
            case pos =>
              have hir : i = (141490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141490
            case neg =>
              by_cases h : i.val < 141492
              case pos =>
                have hir : i = (141491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141491
              case neg =>
                have hir : i = (141492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141492
          case neg =>
            by_cases h : i.val < 141494
            case pos =>
              have hir : i = (141493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141493
            case neg =>
              by_cases h : i.val < 141495
              case pos =>
                have hir : i = (141494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141494
              case neg =>
                have hir : i = (141495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141495
        case neg =>
          by_cases h : i.val < 141499
          case pos =>
            by_cases h : i.val < 141497
            case pos =>
              have hir : i = (141496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141496
            case neg =>
              by_cases h : i.val < 141498
              case pos =>
                have hir : i = (141497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141497
              case neg =>
                have hir : i = (141498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141498
          case neg =>
            by_cases h : i.val < 141500
            case pos =>
              have hir : i = (141499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141499
            case neg =>
              by_cases h : i.val < 141501
              case pos =>
                have hir : i = (141500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141500
              case neg =>
                have hir : i = (141501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141501
      case neg =>
        by_cases h : i.val < 141508
        case pos =>
          by_cases h : i.val < 141505
          case pos =>
            by_cases h : i.val < 141503
            case pos =>
              have hir : i = (141502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141502
            case neg =>
              by_cases h : i.val < 141504
              case pos =>
                have hir : i = (141503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141503
              case neg =>
                have hir : i = (141504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141504
          case neg =>
            by_cases h : i.val < 141506
            case pos =>
              have hir : i = (141505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141505
            case neg =>
              by_cases h : i.val < 141507
              case pos =>
                have hir : i = (141506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141506
              case neg =>
                have hir : i = (141507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141507
        case neg =>
          by_cases h : i.val < 141511
          case pos =>
            by_cases h : i.val < 141509
            case pos =>
              have hir : i = (141508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141508
            case neg =>
              by_cases h : i.val < 141510
              case pos =>
                have hir : i = (141509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141509
              case neg =>
                have hir : i = (141510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141510
          case neg =>
            by_cases h : i.val < 141513
            case pos =>
              by_cases h : i.val < 141512
              case pos =>
                have hir : i = (141511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141511
              case neg =>
                have hir : i = (141512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141512
            case neg =>
              by_cases h : i.val < 141514
              case pos =>
                have hir : i = (141513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141513
              case neg =>
                have hir : i = (141514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141514
    case neg =>
      by_cases h : i.val < 141527
      case pos =>
        by_cases h : i.val < 141521
        case pos =>
          by_cases h : i.val < 141518
          case pos =>
            by_cases h : i.val < 141516
            case pos =>
              have hir : i = (141515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141515
            case neg =>
              by_cases h : i.val < 141517
              case pos =>
                have hir : i = (141516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141516
              case neg =>
                have hir : i = (141517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141517
          case neg =>
            by_cases h : i.val < 141519
            case pos =>
              have hir : i = (141518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141518
            case neg =>
              by_cases h : i.val < 141520
              case pos =>
                have hir : i = (141519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141519
              case neg =>
                have hir : i = (141520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141520
        case neg =>
          by_cases h : i.val < 141524
          case pos =>
            by_cases h : i.val < 141522
            case pos =>
              have hir : i = (141521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141521
            case neg =>
              by_cases h : i.val < 141523
              case pos =>
                have hir : i = (141522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141522
              case neg =>
                have hir : i = (141523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141523
          case neg =>
            by_cases h : i.val < 141525
            case pos =>
              have hir : i = (141524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141524
            case neg =>
              by_cases h : i.val < 141526
              case pos =>
                have hir : i = (141525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141525
              case neg =>
                have hir : i = (141526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141526
      case neg =>
        by_cases h : i.val < 141533
        case pos =>
          by_cases h : i.val < 141530
          case pos =>
            by_cases h : i.val < 141528
            case pos =>
              have hir : i = (141527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141527
            case neg =>
              by_cases h : i.val < 141529
              case pos =>
                have hir : i = (141528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141528
              case neg =>
                have hir : i = (141529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141529
          case neg =>
            by_cases h : i.val < 141531
            case pos =>
              have hir : i = (141530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141530
            case neg =>
              by_cases h : i.val < 141532
              case pos =>
                have hir : i = (141531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141531
              case neg =>
                have hir : i = (141532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141532
        case neg =>
          by_cases h : i.val < 141536
          case pos =>
            by_cases h : i.val < 141534
            case pos =>
              have hir : i = (141533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141533
            case neg =>
              by_cases h : i.val < 141535
              case pos =>
                have hir : i = (141534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141534
              case neg =>
                have hir : i = (141535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141535
          case neg =>
            by_cases h : i.val < 141538
            case pos =>
              by_cases h : i.val < 141537
              case pos =>
                have hir : i = (141536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141536
              case neg =>
                have hir : i = (141537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141537
            case neg =>
              by_cases h : i.val < 141539
              case pos =>
                have hir : i = (141538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141538
              case neg =>
                have hir : i = (141539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I078

/-- The complete scalar relation interval [141540,141640). -/
theorem I079 (i : Fin 149155) (hlo : 141540 ≤ i.val) (hhi : i.val < 141640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 141590
  case pos =>
    by_cases h : i.val < 141565
    case pos =>
      by_cases h : i.val < 141552
      case pos =>
        by_cases h : i.val < 141546
        case pos =>
          by_cases h : i.val < 141543
          case pos =>
            by_cases h : i.val < 141541
            case pos =>
              have hir : i = (141540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141540
            case neg =>
              by_cases h : i.val < 141542
              case pos =>
                have hir : i = (141541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141541
              case neg =>
                have hir : i = (141542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141542
          case neg =>
            by_cases h : i.val < 141544
            case pos =>
              have hir : i = (141543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141543
            case neg =>
              by_cases h : i.val < 141545
              case pos =>
                have hir : i = (141544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141544
              case neg =>
                have hir : i = (141545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141545
        case neg =>
          by_cases h : i.val < 141549
          case pos =>
            by_cases h : i.val < 141547
            case pos =>
              have hir : i = (141546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141546
            case neg =>
              by_cases h : i.val < 141548
              case pos =>
                have hir : i = (141547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141547
              case neg =>
                have hir : i = (141548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141548
          case neg =>
            by_cases h : i.val < 141550
            case pos =>
              have hir : i = (141549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141549
            case neg =>
              by_cases h : i.val < 141551
              case pos =>
                have hir : i = (141550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141550
              case neg =>
                have hir : i = (141551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141551
      case neg =>
        by_cases h : i.val < 141558
        case pos =>
          by_cases h : i.val < 141555
          case pos =>
            by_cases h : i.val < 141553
            case pos =>
              have hir : i = (141552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141552
            case neg =>
              by_cases h : i.val < 141554
              case pos =>
                have hir : i = (141553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141553
              case neg =>
                have hir : i = (141554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141554
          case neg =>
            by_cases h : i.val < 141556
            case pos =>
              have hir : i = (141555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141555
            case neg =>
              by_cases h : i.val < 141557
              case pos =>
                have hir : i = (141556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141556
              case neg =>
                have hir : i = (141557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141557
        case neg =>
          by_cases h : i.val < 141561
          case pos =>
            by_cases h : i.val < 141559
            case pos =>
              have hir : i = (141558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141558
            case neg =>
              by_cases h : i.val < 141560
              case pos =>
                have hir : i = (141559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141559
              case neg =>
                have hir : i = (141560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141560
          case neg =>
            by_cases h : i.val < 141563
            case pos =>
              by_cases h : i.val < 141562
              case pos =>
                have hir : i = (141561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141561
              case neg =>
                have hir : i = (141562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141562
            case neg =>
              by_cases h : i.val < 141564
              case pos =>
                have hir : i = (141563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141563
              case neg =>
                have hir : i = (141564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141564
    case neg =>
      by_cases h : i.val < 141577
      case pos =>
        by_cases h : i.val < 141571
        case pos =>
          by_cases h : i.val < 141568
          case pos =>
            by_cases h : i.val < 141566
            case pos =>
              have hir : i = (141565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141565
            case neg =>
              by_cases h : i.val < 141567
              case pos =>
                have hir : i = (141566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141566
              case neg =>
                have hir : i = (141567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141567
          case neg =>
            by_cases h : i.val < 141569
            case pos =>
              have hir : i = (141568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141568
            case neg =>
              by_cases h : i.val < 141570
              case pos =>
                have hir : i = (141569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141569
              case neg =>
                have hir : i = (141570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141570
        case neg =>
          by_cases h : i.val < 141574
          case pos =>
            by_cases h : i.val < 141572
            case pos =>
              have hir : i = (141571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141571
            case neg =>
              by_cases h : i.val < 141573
              case pos =>
                have hir : i = (141572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141572
              case neg =>
                have hir : i = (141573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141573
          case neg =>
            by_cases h : i.val < 141575
            case pos =>
              have hir : i = (141574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141574
            case neg =>
              by_cases h : i.val < 141576
              case pos =>
                have hir : i = (141575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141575
              case neg =>
                have hir : i = (141576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141576
      case neg =>
        by_cases h : i.val < 141583
        case pos =>
          by_cases h : i.val < 141580
          case pos =>
            by_cases h : i.val < 141578
            case pos =>
              have hir : i = (141577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141577
            case neg =>
              by_cases h : i.val < 141579
              case pos =>
                have hir : i = (141578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141578
              case neg =>
                have hir : i = (141579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141579
          case neg =>
            by_cases h : i.val < 141581
            case pos =>
              have hir : i = (141580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141580
            case neg =>
              by_cases h : i.val < 141582
              case pos =>
                have hir : i = (141581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141581
              case neg =>
                have hir : i = (141582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141582
        case neg =>
          by_cases h : i.val < 141586
          case pos =>
            by_cases h : i.val < 141584
            case pos =>
              have hir : i = (141583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141583
            case neg =>
              by_cases h : i.val < 141585
              case pos =>
                have hir : i = (141584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141584
              case neg =>
                have hir : i = (141585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141585
          case neg =>
            by_cases h : i.val < 141588
            case pos =>
              by_cases h : i.val < 141587
              case pos =>
                have hir : i = (141586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141586
              case neg =>
                have hir : i = (141587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141587
            case neg =>
              by_cases h : i.val < 141589
              case pos =>
                have hir : i = (141588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141588
              case neg =>
                have hir : i = (141589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141589
  case neg =>
    by_cases h : i.val < 141615
    case pos =>
      by_cases h : i.val < 141602
      case pos =>
        by_cases h : i.val < 141596
        case pos =>
          by_cases h : i.val < 141593
          case pos =>
            by_cases h : i.val < 141591
            case pos =>
              have hir : i = (141590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141590
            case neg =>
              by_cases h : i.val < 141592
              case pos =>
                have hir : i = (141591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141591
              case neg =>
                have hir : i = (141592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141592
          case neg =>
            by_cases h : i.val < 141594
            case pos =>
              have hir : i = (141593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141593
            case neg =>
              by_cases h : i.val < 141595
              case pos =>
                have hir : i = (141594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141594
              case neg =>
                have hir : i = (141595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141595
        case neg =>
          by_cases h : i.val < 141599
          case pos =>
            by_cases h : i.val < 141597
            case pos =>
              have hir : i = (141596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141596
            case neg =>
              by_cases h : i.val < 141598
              case pos =>
                have hir : i = (141597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141597
              case neg =>
                have hir : i = (141598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141598
          case neg =>
            by_cases h : i.val < 141600
            case pos =>
              have hir : i = (141599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141599
            case neg =>
              by_cases h : i.val < 141601
              case pos =>
                have hir : i = (141600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141600
              case neg =>
                have hir : i = (141601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141601
      case neg =>
        by_cases h : i.val < 141608
        case pos =>
          by_cases h : i.val < 141605
          case pos =>
            by_cases h : i.val < 141603
            case pos =>
              have hir : i = (141602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141602
            case neg =>
              by_cases h : i.val < 141604
              case pos =>
                have hir : i = (141603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141603
              case neg =>
                have hir : i = (141604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141604
          case neg =>
            by_cases h : i.val < 141606
            case pos =>
              have hir : i = (141605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141605
            case neg =>
              by_cases h : i.val < 141607
              case pos =>
                have hir : i = (141606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141606
              case neg =>
                have hir : i = (141607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141607
        case neg =>
          by_cases h : i.val < 141611
          case pos =>
            by_cases h : i.val < 141609
            case pos =>
              have hir : i = (141608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141608
            case neg =>
              by_cases h : i.val < 141610
              case pos =>
                have hir : i = (141609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141609
              case neg =>
                have hir : i = (141610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141610
          case neg =>
            by_cases h : i.val < 141613
            case pos =>
              by_cases h : i.val < 141612
              case pos =>
                have hir : i = (141611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141611
              case neg =>
                have hir : i = (141612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141612
            case neg =>
              by_cases h : i.val < 141614
              case pos =>
                have hir : i = (141613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141613
              case neg =>
                have hir : i = (141614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141614
    case neg =>
      by_cases h : i.val < 141627
      case pos =>
        by_cases h : i.val < 141621
        case pos =>
          by_cases h : i.val < 141618
          case pos =>
            by_cases h : i.val < 141616
            case pos =>
              have hir : i = (141615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141615
            case neg =>
              by_cases h : i.val < 141617
              case pos =>
                have hir : i = (141616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141616
              case neg =>
                have hir : i = (141617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141617
          case neg =>
            by_cases h : i.val < 141619
            case pos =>
              have hir : i = (141618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141618
            case neg =>
              by_cases h : i.val < 141620
              case pos =>
                have hir : i = (141619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141619
              case neg =>
                have hir : i = (141620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141620
        case neg =>
          by_cases h : i.val < 141624
          case pos =>
            by_cases h : i.val < 141622
            case pos =>
              have hir : i = (141621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141621
            case neg =>
              by_cases h : i.val < 141623
              case pos =>
                have hir : i = (141622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141622
              case neg =>
                have hir : i = (141623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141623
          case neg =>
            by_cases h : i.val < 141625
            case pos =>
              have hir : i = (141624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141624
            case neg =>
              by_cases h : i.val < 141626
              case pos =>
                have hir : i = (141625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141625
              case neg =>
                have hir : i = (141626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141626
      case neg =>
        by_cases h : i.val < 141633
        case pos =>
          by_cases h : i.val < 141630
          case pos =>
            by_cases h : i.val < 141628
            case pos =>
              have hir : i = (141627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141627
            case neg =>
              by_cases h : i.val < 141629
              case pos =>
                have hir : i = (141628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141628
              case neg =>
                have hir : i = (141629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141629
          case neg =>
            by_cases h : i.val < 141631
            case pos =>
              have hir : i = (141630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141630
            case neg =>
              by_cases h : i.val < 141632
              case pos =>
                have hir : i = (141631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141631
              case neg =>
                have hir : i = (141632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141632
        case neg =>
          by_cases h : i.val < 141636
          case pos =>
            by_cases h : i.val < 141634
            case pos =>
              have hir : i = (141633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_141633
            case neg =>
              by_cases h : i.val < 141635
              case pos =>
                have hir : i = (141634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141634
              case neg =>
                have hir : i = (141635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141635
          case neg =>
            by_cases h : i.val < 141638
            case pos =>
              by_cases h : i.val < 141637
              case pos =>
                have hir : i = (141636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141636
              case neg =>
                have hir : i = (141637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141637
            case neg =>
              by_cases h : i.val < 141639
              case pos =>
                have hir : i = (141638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141638
              case neg =>
                have hir : i = (141639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_141639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I079

end Elkies28.K28ScalarFactorization.Intervals
